import OMAStatements.S_mo_393940
open OMA.S_mo_393940 MeasureTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393940.main) := by
  intro h
  obtain ⟨K, hK, hu⟩ := h CompactlySupported (fun _ h' => h') (SchwartzMap.integralCLM ℂ volume)
  obtain ⟨M, hM⟩ := hK.bddAbove
  let b : ContDiffBump (M + 3) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := Complex.ofRealCLM ∘ (b : ℝ → ℝ)
  have hgc : HasCompactSupport g :=
    b.hasCompactSupport.comp_left (g := Complex.ofRealCLM) (by simp)
  have hgd : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ := hgc.toSchwartzMap hgd
  have hdis : Disjoint K (tsupport φ) := by
    refine Set.disjoint_left.mpr fun x hx hxφ => ?_
    have hx' := tsupport_comp_subset (g := (Complex.ofRealCLM : ℝ → ℂ)) (by simp) (b : ℝ → ℝ) hxφ
    rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx'
    have hb := hM hx
    have hle := (abs_le.mp hx').1
    linarith
  have hz := hu φ hgc hdis
  change (∫ x, ((b x : ℝ) : ℂ)) = 0 at hz
  exact (b.integral_pos (μ := volume)).ne' (by exact_mod_cast hz)
