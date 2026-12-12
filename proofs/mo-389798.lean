import OMAStatements.S_mo_389798
open Set Filter Topology OMA.S_mo_389798
private def F (x : ℝ) := max x (2*x)
private lemma leftF {x : ℝ} (h : x < 0) : F =ᶠ[𝓝 x] id :=
  (gt_mem_nhds h).mono fun y hy => max_eq_left (by linarith)
private lemma rightF {x : ℝ} (h : 0 < x) : F =ᶠ[𝓝 x] (fun y => 2*y) :=
  (lt_mem_nhds h).mono fun y hy => max_eq_right (by linarith)
private lemma semiF : SemiAnalytic F := by
 intro a
 refine ⟨univ, Filter.univ_mem, _, Signs.conj (Signs.conj (Signs.negation (Signs.pos (fun q => q.1-q.2) (fun x _ => analyticAt_fst.sub analyticAt_snd))) (Signs.negation (Signs.pos (fun q => q.1+q.1-q.2) (fun x _ => (analyticAt_fst.add analyticAt_fst).sub analyticAt_snd)))) (Signs.negation (Signs.conj (Signs.pos (fun q => q.2-q.1) (fun x _ => analyticAt_snd.sub analyticAt_fst)) (Signs.pos (fun q => q.2-(q.1+q.1)) (fun x _ => analyticAt_snd.sub (analyticAt_fst.add analyticAt_fst))))), ?_⟩
 intro q _; simp only [F, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq]; grind
private lemma sc {x : ℝ} {A : ℝ →L[ℝ] ℝ} (ha : ∀ᶠ y in 𝓝 x, fderiv ℝ F y = A) (hd : DifferentiableAt ℝ F x) : clarke F x = {A} := by
 have he : {g | ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) ∧ (∀ i, DifferentiableAt ℝ F (u i)) ∧ Tendsto (fun i => fderiv ℝ F (u i)) atTop (𝓝 g)} = {A} := by
  ext g; constructor
  · rintro ⟨u,hu,_,hg⟩; exact tendsto_nhds_unique hg (tendsto_const_nhds.congr' (EventuallyEq.symm (hu.eventually ha)))
  · rintro rfl; exact ⟨fun _ => x,tendsto_const_nhds,fun _ => hd,by simp [ha.self_of_nhds]⟩
 simp [clarke, he]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389798.main) := by
 intro H
 have e : {x | F x ≤ 0} = Iic 0 := by ext x; simp [F]; intro h; linarith
 have hl : LocallyLipschitz F := by
  unfold F
  simpa [two_mul] using ((LipschitzWith.id (α := ℝ)).max (LipschitzWith.id.add LipschitzWith.id)).locallyLipschitz
 obtain ⟨L,hL,h⟩ := H ℝ F hl semiF (e ▸ isClosed_Iic) (by rw [e, compl_Iic]; intro x hx; exact (by fun_prop : AnalyticAt ℝ (fun y : ℝ => 2*y) x).congr (rightF hx).symm) (by rw [e, interior_Iic]; intro x hx; exact analyticAt_id.congr (leftF hx).symm) (Icc (-1) 1) (convex_Icc ..) isCompact_Icc
 obtain ⟨d,hd,hh⟩ := h 0 (by norm_num)
 obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hd zero_lt_one) (by positivity : (0 : ℝ) < 1/(2*L)))
 obtain ⟨⟨htd,ht1⟩,htL⟩ := lt_min_iff.mp ht' |>.imp_left lt_min_iff.mp
 have hi := hh (-t) (by simp [Metric.mem_ball, abs_of_pos ht, ht1.le, htd]; linarith) t (by simp [Metric.mem_ball, abs_of_pos ht, ht1.le, htd]; linarith) (by linarith)
 let A := ContinuousLinearMap.id ℝ ℝ
 have a {y : ℝ} (hy : y < 0) : HasFDerivAt F A y := (hasFDerivAt_id y).congr_of_eventuallyEq (leftF hy)
 have b {y : ℝ} (hy : 0 < y) : HasFDerivAt F ((2:ℝ) • A) y := ((hasFDerivAt_id y).const_smul (2:ℝ)).congr_of_eventuallyEq (rightF hy)
 rw [sc (A := A) ((gt_mem_nhds (show (-t : ℝ) < 0 by linarith)).mono fun y hy => (a hy).fderiv) (a (by linarith)).differentiableAt, sc (A := (2:ℝ) • A) ((lt_mem_nhds ht).mono fun y hy => (b hy).fderiv) (b ht).differentiableAt] at hi
 simp [two_smul, A, Real.norm_eq_abs, abs_of_nonpos (by linarith : -t-t ≤ 0)] at hi
 have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2*L)).mp htL
 linarith
