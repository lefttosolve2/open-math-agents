import OMAStatements.S_mo_332575

open OMA.S_mo_332575
open Filter Topology Set

private theorem reebDer (x : ℝ) (hl : -1 < x) (hr : x < 1) :
    deriv reebF x = 2 * x / (1 - x ^ 2) := by
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  have h := ((hasDerivAt_id x).pow 2).const_sub 1
  have hd := (h.log hn).neg
  have he : reebF = fun y => -Real.log (1 - y ^ 2) := by
    funext y
    simp [reebF, Real.log_abs]
  rw [he]
  convert hd.deriv using 1 <;> simp <;> ring

private theorem reebInvDer (x : ℝ) (hl : -1 < x) (hr : x < 1) (hx : x ≠ 0) :
    deriv (fun y => 1 / deriv reebF y) x = (-1 / x ^ 2 - 1) / 2 := by
  have he : (fun y => 1 / deriv reebF y) =ᶠ[𝓝 x] (fun y : ℝ => (y⁻¹ - y) / 2) := by
    filter_upwards [eventually_gt_nhds hl, eventually_lt_nhds hr,
      IsOpen.eventually_mem isOpen_ne (show x ∈ {y : ℝ | y ≠ 0} from hx)] with y hyl hyr hy
    have hyn : y ≠ 0 := hy
    have hn : 1 - y ^ 2 ≠ 0 := by nlinarith
    rw [reebDer y hyl hyr]
    field_simp
    <;> ring
  rw [he.deriv_eq]
  have hd := (((hasDerivAt_id x).inv hx).sub (hasDerivAt_id x)).div_const 2
  simpa using hd.deriv

private theorem reebLim (a : ℝ) (l : Filter ℝ) (ha : a ^ 2 = 1)
    (ht : Tendsto id l (𝓝 a)) (hi : ∀ᶠ x in l, -1 < x ∧ x < 1) :
    Tendsto reebF l atTop := by
  have hp : Tendsto (fun x : ℝ => 1 - x ^ 2) l (𝓝 0) := by
    have h : Continuous (fun x : ℝ => 1 - x ^ 2) := by fun_prop
    simpa [Function.comp_def, ha] using h.continuousAt.tendsto.comp ht
  have hp' : Tendsto (fun x : ℝ => 1 - x ^ 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
    filter_upwards [hi] with x hx
    change 0 < 1 - x ^ 2
    nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]
  change Tendsto (fun x => -Real.log |1 - x ^ 2|) l atTop
  simp only [Real.log_abs]
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hp')

private theorem reebInvLim (a : ℝ) (l : Filter ℝ) (ha : a ^ 2 = 1)
    (ht : Tendsto id l (𝓝 a)) (hi : ∀ᶠ x in l, -1 < x ∧ x < 1 ∧ x ≠ 0) :
    Tendsto (deriv fun y => 1 / deriv reebF y) l (𝓝 (-1)) := by
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  have hc : ContinuousAt (fun x : ℝ => (-1 / x ^ 2 - 1) / 2) a := by
    fun_prop (disch := first | positivity | exact pow_ne_zero _ hne | norm_num)
  have ht' : Tendsto (fun x : ℝ => (-1 / x ^ 2 - 1) / 2) l (𝓝 (-1)) := by
    have h := hc.tendsto.comp ht
    norm_num [Function.comp_def, ha] at h
    exact h
  apply ht'.congr'
  filter_upwards [hi] with x hx
  exact (reebInvDer x hx.1 hx.2.1 hx.2.2).symm

theorem OMA.solution : type_of% @OMA.S_mo_332575.main := by
  have hp : ∀ᶠ x : ℝ in 𝓝[<] 1, -1 < x ∧ x < 1 ∧ x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)),
      (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)] with x hp hx
    exact ⟨by linarith, hx, ne_of_gt hp⟩
  have hm : ∀ᶠ x : ℝ in 𝓝[>] (-1), -1 < x ∧ x < 1 ∧ x ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show (-1 : ℝ) < 0 by norm_num)),
      (self_mem_nhdsWithin : Ioi (-1 : ℝ) ∈ 𝓝[>] (-1))] with x hp hx
    exact ⟨hx, by linarith, ne_of_lt hp⟩
  have tp : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tm : Tendsto id (𝓝[>] (-1 : ℝ)) (𝓝 (-1)) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨reebLim 1 _ (by norm_num) tp (hp.mono fun _ h => ⟨h.1,h.2.1⟩),
    reebLim (-1) _ (by norm_num) tm (hm.mono fun _ h => ⟨h.1,h.2.1⟩),
    reebInvLim 1 _ (by norm_num) tp hp,
    reebInvLim (-1) _ (by norm_num) tm hm⟩
