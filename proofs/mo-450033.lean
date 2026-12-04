import OMAStatements.S_mo_450033

open Filter
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  let g : ℝ → ℝ := fun x => expNegInvGlue (x - 1)
  have hg : ContDiff ℝ ∞ g := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + g z.1)
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 - g z.1)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_snd.add (hg.comp contDiff_fst))
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_snd.sub (hg.comp contDiff_fst))
  let f : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
    { toEquiv := ⟨F, G, fun z => by simp [F, G], fun z => by simp [F, G]⟩
      contMDiff_toFun := hF.contMDiff
      contMDiff_invFun := hG.contMDiff }
  let p : ℝ × ℝ := (0, 0)
  have hnear : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.1 < 1 :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num [p])
  have hid : (f : ℝ × ℝ → ℝ × ℝ) =ᶠ[𝓝 p] id :=
    hnear.mono fun z hz => by
      change (z.1, z.2 + g z.1) = z
      rw [show g z.1 = 0 from expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz.le), add_zero]
  have hjet (n : ℕ) :
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p f)
          (extChartAt 𝓘(ℝ, ℝ × ℝ) p p) =
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p id)
          (extChartAt 𝓘(ℝ, ℝ × ℝ) p p) := by
    simpa only [writtenInExtChartAt_model_space, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq] using (hid.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  have hfix : f p = p := hid.eq_of_nhds
  have he := congrArg Prod.snd (h (ℝ × ℝ) (ℝ × ℝ) p f hfix hjet (2, 0))
  have he' : expNegInvGlue ((2 : ℝ) - 1) = 0 := by
    change 0 + expNegInvGlue ((2 : ℝ) - 1) = 0 at he
    simpa only [zero_add] using he
  exact (expNegInvGlue.pos_of_pos (show 0 < (2 : ℝ) - 1 by norm_num)).ne' he'
