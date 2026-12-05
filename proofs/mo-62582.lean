import OMAStatements.S_mo_62582

namespace OMA.S_mo_62582
open Filter
open scoped Topology

noncomputable def SS (k : ℝ) : ℝ :=
  (Real.sqrt 2 + u k / v k) / (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) / k
noncomputable def WW (k : ℝ) : ℝ := 1 / (k + 1) + SS k

lemma key1 (k : ℝ) (hk : 1 < k) :
    value k * (radius k - 1) * Real.sqrt (radius k - 1) =
      (Real.sqrt 2 + u k / v k) / SS k * WW k * Real.sqrt (WW k) := by
  have ha : 0 < u k := Real.sqrt_pos.2 (by nlinarith)
  have hb : 0 < v k := Real.sqrt_pos.2 (by nlinarith)
  have ha2 : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hb2 : (v k) ^ 2 = 2 * k ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hSpos : 0 < SS k := by unfold SS; positivity
  have hWpos : 0 < WW k := by unfold WW; have : 0 < k + 1 := by linarith
                              positivity
  have hS : radius k - k = (u k) ^ 2 * SS k := by
    unfold radius SS
    field_simp
    ring
  have hR1 : radius k - 1 = (u k) ^ 2 * WW k := by
    unfold WW
    have : k + 1 ≠ 0 := by linarith
    rw [mul_add, ← hS, ha2]
    field_simp
    ring
  have hval : value k = (Real.sqrt 2 + u k / v k) / ((u k) ^ 3 * SS k) := by
    unfold value
    rw [hS, Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    change (Real.sqrt 2 / u k + 1 / v k) / ((u k) ^ 2 * SS k) = _
    field_simp
  have hsq : Real.sqrt (radius k - 1) = u k * Real.sqrt (WW k) := by
    rw [hR1, Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  rw [hsq, hval, hR1]
  field_simp

lemma part1 : Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
  have hu : Tendsto u (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => Real.sqrt (k ^ 2 - 1)) (𝓝 1) (𝓝 (Real.sqrt ((1:ℝ) ^ 2 - 1))) :=
      ((continuous_id.pow 2).sub continuous_const).sqrt.tendsto 1
    have h := this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    norm_num at h
    exact h
  have hv : Tendsto v (𝓝[>] 1) (𝓝 1) := by
    have : Tendsto (fun k : ℝ => Real.sqrt (2 * k ^ 2 - 1)) (𝓝 1)
        (𝓝 (Real.sqrt (2 * (1:ℝ) ^ 2 - 1))) :=
      ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).sqrt.tendsto 1
    have h := this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    norm_num at h
    exact h
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hq : Tendsto (fun k => u k / v k) (𝓝[>] 1) (𝓝 0) := by
    have h := hu.div hv one_ne_zero
    rw [zero_div] at h
    exact h
  have hS : Tendsto SS (𝓝[>] 1) (𝓝 1) := by
    have := ((tendsto_const_nhds (x := Real.sqrt 2)).add hq).div
      ((tendsto_const_nhds (x := Real.sqrt 2)).add ((hu.pow 3).div (hv.pow 3) (by norm_num)))
      (by simpa using h2)
    have := this.div hk one_ne_zero
    have e : (Real.sqrt 2 + 0) / (Real.sqrt 2 + 0 ^ 3 / 1 ^ 3) / 1 = (1:ℝ) := by
      simp [h2]
    rw [e] at this
    exact this
  have hW : Tendsto WW (𝓝[>] 1) (𝓝 (3 / 2)) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).div (hk.add (tendsto_const_nhds (x := (1:ℝ))))
      (by norm_num)).add hS
    have e : (1:ℝ) / (1 + 1) + 1 = 3 / 2 := by norm_num
    rw [e] at this
    exact this
  have hlim := ((((tendsto_const_nhds (x := Real.sqrt 2)).add hq).div hS one_ne_zero).mul hW).mul
    hW.sqrt
  have hev : ∀ᶠ k in 𝓝[>] (1:ℝ), (Real.sqrt 2 + u k / v k) / SS k * WW k * Real.sqrt (WW k) =
      value k * (radius k - 1) * Real.sqrt (radius k - 1) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (key1 k hk).symm
  refine (Tendsto.congr' hev ?_)
  simpa using hlim

noncomputable def XX (k : ℝ) : ℝ := Real.sqrt (1 - (k ^ 2)⁻¹)
noncomputable def YY (k : ℝ) : ℝ := Real.sqrt (2 - (k ^ 2)⁻¹)
noncomputable def RR (x y : ℝ) : ℝ := (Real.sqrt 2 / x + 1 / y) / (Real.sqrt 2 / x ^ 3 + 1 / y ^ 3)

lemma key2 (k : ℝ) (hk : 1 < k) :
    value k * (radius k) ^ 2 =
      (Real.sqrt 2 / XX k + 1 / YY k) * (RR (XX k) (YY k) + 1) ^ 2 / RR (XX k) (YY k) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hx : 0 < XX k := Real.sqrt_pos.2 (by
    have : (k ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk2
    linarith)
  have hy : 0 < YY k := Real.sqrt_pos.2 (by
    have : (k ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk2
    linarith)
  have hu : u k = k * XX k := by
    unfold u XX
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    congr 1
    field_simp
  have hv : v k = k * YY k := by
    unfold v YY
    rw [← Real.sqrt_sq hk0.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
    congr 1
    field_simp
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hRpos : 0 < RR (XX k) (YY k) := by unfold RR; positivity
  have hrad : radius k = k * (RR (XX k) (YY k) + 1) := by
    unfold radius RR
    rw [hu, hv]
    field_simp
  have hRne : RR (XX k) (YY k) ≠ 0 := hRpos.ne'
  have hval : value k = (Real.sqrt 2 / XX k + 1 / YY k) / (k ^ 2 * RR (XX k) (YY k)) := by
    unfold value
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, hrad]
    change (Real.sqrt 2 / u k + 1 / v k) / _ = _
    rw [hu, hv]
    field_simp
    ring_nf
    rw [mul_inv_cancel₀ hRne]
  rw [hval, hrad]
  field_simp

lemma part2 : Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
  have hinv : Tendsto (fun k : ℝ => (k ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hX : Tendsto XX atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).sqrt
    rw [sub_zero, Real.sqrt_one] at h
    exact h
  have hY : Tendsto YY atTop (𝓝 (Real.sqrt 2)) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).sub hinv).sqrt
    rw [sub_zero] at h
    exact h
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hA := ((tendsto_const_nhds (x := Real.sqrt 2)).div hX one_ne_zero).add
    ((tendsto_const_nhds (x := (1:ℝ))).div hY h2)
  have hB := ((tendsto_const_nhds (x := Real.sqrt 2)).div (hX.pow 3) (by norm_num)).add
    ((tendsto_const_nhds (x := (1:ℝ))).div (hY.pow 3) (by positivity))
  have hpos : (0:ℝ) < Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3 := by positivity
  have hpos' : (0:ℝ) < Real.sqrt 2 / 1 + 1 / Real.sqrt 2 := by positivity
  have hR := hA.div hB hpos.ne'
  have hlim := (hA.mul ((hR.add (tendsto_const_nhds (x := (1:ℝ)))).pow 2)).div hR
    (div_pos hpos' hpos).ne'
  have hev : ∀ᶠ k in atTop, (Real.sqrt 2 / XX k + 1 / YY k) * (RR (XX k) (YY k) + 1) ^ 2 /
      RR (XX k) (YY k) = value k * (radius k) ^ 2 := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    exact (key2 k hk).symm
  refine Tendsto.congr' hev ?_
  have e : (Real.sqrt 2 / 1 + 1 / Real.sqrt 2) *
      ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3) + 1) ^ 2 /
      ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / Real.sqrt 2 ^ 3)) =
      121 / (10 * Real.sqrt 2) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, hs]
    rw [hs3]
    field_simp
    ring_nf
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs]
    norm_num
  rw [← e]
  exact hlim

end OMA.S_mo_62582

theorem OMA.solution : type_of% @OMA.S_mo_62582.main :=
  ⟨OMA.S_mo_62582.part1, OMA.S_mo_62582.part2⟩
