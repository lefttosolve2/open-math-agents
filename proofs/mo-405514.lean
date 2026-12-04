import OMAStatements.S_mo_405514

open Filter Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro h
  let K := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have h0 : (0 : ℂ) ∈ K := ⟨0, by simp, by simp⟩
  have h1 : (1 : ℂ) ∈ K := ⟨1, by simp, by simp⟩
  have hKconn : IsPreconnected K :=
    (convex_Icc _ _).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  let d : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ u
  have hd : HasStrictDerivAt (fun z : ℂ => z ^ 2) 2 1 := by
    simpa using hasStrictDerivAt_pow 2 (1 : ℂ)
  have hd' : HasStrictFDerivAt (fun z : ℂ => z ^ 2) d.toContinuousLinearMap 1 := by
    have he : d.toContinuousLinearMap = (1 : ℂ →L[ℂ] ℂ).smulRight 2 := by
      ext
      simp [d, u]
    rw [he]
    exact hd
  let e := hd'.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)
  have he (z : ℂ) : e z = z ^ 2 := rfl
  have hes : (1 : ℂ) ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  have hea : AnalyticAt ℂ (fun z => e z) 1 := by simp only [he]; fun_prop
  have hei : AnalyticAt ℂ (fun w => e.symm w) (e 1) :=
    e.analyticAt_symm' hes hea hd'.hasFDerivAt.fderiv
  obtain ⟨U, ε, Φ, hU, hKU, hε, hΦ, hinit, hloc⟩ := h K hK 1 h1 e hes hea hei 1
  let C := connectedComponentIn U (1 : ℂ)
  let D := ball (0 : ℂ) ε ×ˢ C
  have hC : C ⊆ U := connectedComponentIn_subset _ _
  have hKC : K ⊆ C := hKconn.subset_connectedComponentIn h1 hKU
  have hD : IsPreconnected D :=
    (convex_ball (0 : ℂ) ε).isPreconnected.prod isPreconnected_connectedComponentIn
  have hD1 : ((0 : ℂ), (1 : ℂ)) ∈ D := ⟨mem_ball_self hε, hKC h1⟩
  have hleft : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => Φ tz ^ 2) D :=
    fun tz ht => (hΦ tz ⟨ht.1, hC ht.2⟩).pow 2
  have hright : AnalyticOnNhd ℂ (fun tz : ℂ × ℂ => tz.2 ^ 2 + tz.1) D :=
    fun _ _ => (analyticAt_snd.pow 2).add analyticAt_fst
  have ha : Continuous fun tz : ℂ × ℂ => e tz.2 + tz.1 * (1 : ℂ) := by
    simp only [he]
    fun_prop
  have htgt : ∀ᶠ tz : ℂ × ℂ in 𝓝 ((0 : ℂ), (1 : ℂ)),
      e tz.2 + tz.1 * 1 ∈ e.target := by
    have hm : (e (1 : ℂ) + 0 * 1) ∈ e.target := by simpa using e.map_source hes
    exact ha.continuousAt (e.open_target.mem_nhds hm)
  have hnear : (fun tz : ℂ × ℂ => Φ tz ^ 2) =ᶠ[𝓝 ((0 : ℂ), (1 : ℂ))]
      (fun tz => tz.2 ^ 2 + tz.1) := by
    filter_upwards [hloc, htgt] with tz htz ht
    change Φ tz = e.symm (e tz.2 + tz.1 * 1) at htz
    have hij := e.right_inv ht
    rw [he] at hij
    simpa [htz, he] using hij
  have heq := hleft.eqOn_of_preconnected_of_eventuallyEq hright hD hD1 hnear
  have hzero : (0 : ℂ) ∈ C := hKC h0
  have hnear0 : (fun t : ℂ => Φ (t, 0) ^ 2) =ᶠ[𝓝 (0 : ℂ)] (fun t => t) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with t ht
    simpa using heq (show (t, 0) ∈ D from ⟨ht, hzero⟩)
  have hz : AnalyticAt ℂ (fun t : ℂ => Φ (t, 0)) 0 := by
    have hφ0 := hΦ (0, 0) ⟨mem_ball_self hε, hKU h0⟩
    exact hφ0.comp_of_eq (show AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 by fun_prop) rfl
  have hz' : HasDerivAt (fun t : ℂ => Φ (t, 0) ^ 2) 0 0 := by
    simpa [hinit 0 (hKU h0)] using hz.differentiableAt.hasDerivAt.fun_pow 2
  have hbad := hz'.congr_of_eventuallyEq hnear0.symm
  have he0 := hbad.unique (hasDerivAt_id (0 : ℂ))
  exact zero_ne_one he0
