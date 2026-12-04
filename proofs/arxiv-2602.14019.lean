import OMAStatements.S_arxiv_2602_14019

open Real Set MeasureTheory intervalIntegral
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ hμ' hA hB hC hD hf _ hineq t ht
  let e := μ+1/2
  let w (s : ℝ) := f (max s 0)/(1+max s 0)^(1/2-μ)
  let a := A+C*(1+t)^D
  let G (s : ℝ) := B/e*(1+s)^e
  let F (s : ℝ) := a+B*(∫ x in (0:ℝ)..s, w x)
  let H (s : ℝ) := Real.exp (-G s)*F s
  have he : 0 < e := by dsimp [e]; linarith
  have hpos (s : ℝ) : 0 < 1+max s 0 := by positivity
  have hw : Continuous w := by
    have hf' : Continuous (fun s : ℝ => f (max s 0)) :=
      hf.comp_continuous (continuous_id.max continuous_const) (fun s => mem_Ici.mpr (le_max_right s 0))
    exact hf'.div ((continuous_const.add (continuous_id.max continuous_const)).rpow_const
      (fun s => Or.inl (hpos s).ne')) (fun s => (rpow_pos_of_pos (hpos s) _).ne')
  have hF (s : ℝ) : HasDerivAt F (B*w s) s := by
    have hi := integral_hasDerivAt_right (hw.intervalIntegrable 0 s)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
    exact (hi.const_mul B).const_add a
  have hG {s : ℝ} (hs : 0 ≤ s) : HasDerivAt G (B/(1+s)^(1/2-μ)) s := by
    have hp : 0 < 1+s := by linarith
    have h := (((hasDerivAt_id s).const_add 1).rpow_const (p := e) (Or.inl hp.ne')).const_mul (B/e)
    have hh : (B/e)*(1*e*(1+s)^(e-1)) = B / (1+s)^(1/2-μ) := by
      rw [one_mul, show e-1 = -(1/2-μ) by dsimp [e]; ring, Real.rpow_neg hp.le]
      field_simp [(Real.rpow_pos_of_pos hp (1/2-μ)).ne',he.ne']
    simpa only [G,id_eq,hh] using h
  have hFbound {s : ℝ} (hs : s ∈ Icc (0:ℝ) t) : f s ≤ F s := by
    have hi : (∫ x in (0:ℝ)..s, w x) =
        ∫ x in (0:ℝ)..s, f x/(1+x)^(1/2-μ) := by
      apply integral_congr
      intro x hx
      have hxn : 0 ≤ x := by
        rw [uIcc_of_le hs.1] at hx
        exact hx.1
      simp [w,max_eq_left hxn]
    have hp : (1+s)^D ≤ (1+t)^D := Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hD
    dsimp [F,a]
    rw [hi]
    linarith [hineq s hs.1,mul_le_mul_of_nonneg_left hp hC]
  have hH {s : ℝ} (hs : 0 ≤ s) :
      HasDerivAt H (Real.exp (-G s)*(B*w s-(B/(1+s)^(1/2-μ))*F s)) s := by
    have hh := ((hG hs).neg.exp).mul (hF s)
    have hcoef : Real.exp (-G s)*(B*w s-(B/(1+s)^(1/2-μ))*F s) =
        Real.exp ((-G) s)*(-(B/(1+s)^(1/2-μ)))*F s + Real.exp ((-G) s)*(B*w s) := by
      change Real.exp (-G s)*(B*w s-(B/(1+s)^(1/2-μ))*F s) =
        Real.exp (-G s)*(-(B/(1+s)^(1/2-μ)))*F s + Real.exp (-G s)*(B*w s)
      ring
    rw [hcoef]
    exact hh
  have hanti : AntitoneOn H (Icc (0:ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hH hs.1).continuousAt.continuousWithinAt
    · intro s hs
      exact (hH ((interior_subset hs : s ∈ Icc (0:ℝ) t).1)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc (0:ℝ) t := interior_subset hs
      rw [(hH hs'.1).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _)
      have hw' : B*w s = (B/(1+s)^(1/2-μ))*f s := by
        simp only [w,max_eq_left hs'.1]
        ring
      rw [hw',sub_nonpos]
      exact mul_le_mul_of_nonneg_left (hFbound hs')
        (div_nonneg hB.le (rpow_nonneg (by linarith [hs'.1]) _))
  have hHle := hanti (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) ht
  have hF0 : F 0 = a := by simp [F]
  have hG0 : 0 ≤ G 0 := by simp [G,div_nonneg hB.le he.le]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hHa : H t ≤ a := by
    calc
      H t ≤ H 0 := hHle
      _ ≤ a := by
        dsimp [H]
        rw [hF0]
        have hG : exp (-G 0) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hG0)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hG ha
  apply (hFbound (show t ∈ Icc (0:ℝ) t from ⟨ht,le_rfl⟩)).trans
  change F t ≤ Real.exp (G t)*a
  calc
    F t ≤ a / Real.exp (-G t) := (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [H,mul_comm] using hHa)
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
