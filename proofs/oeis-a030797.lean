import OMAStatements.S_oeis_a030797

open Filter Topology OMA.S_oeis_a030797

private theorem stepPos {x : ℝ} (h : 0 < x) : 0 < step x := by
  unfold step
  positivity

private theorem growsBelow {x : ℝ} (hx : 0 < x) (hle : x ≤ 1) : x < step x := by
  have hlog := Real.log_nonpos hx.le hle
  have hlogbound := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlogbound
  have hmul := mul_le_mul_of_nonneg_left hlogbound hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hmul
  unfold step
  rw [abs_of_nonpos hlog, lt_div_iff₀ (by linarith)]
  nlinarith

private theorem stepContinuous {x : ℝ} (h : 0 < x) : ContinuousAt step x := by
  unfold step
  exact (continuousAt_const.add continuousAt_id).div
    (continuousAt_const.add (Real.continuousAt_log h.ne').abs) (by positivity)

private theorem fixedUnique {x L : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L)
    (he : x * Real.log x = 1) (hL' : L * Real.log L = 1) : x = L := by
  have hmono : StrictMonoOn (fun x : ℝ => x * Real.log x) (Set.Ici 1) := by
    intro a ha b hb hab
    have ha' : 1 ≤ a := ha
    have hlog := Real.log_lt_log (show 0 < a by linarith) hab
    have hpos := Real.log_nonneg ha'
    calc
      a * Real.log a ≤ b * Real.log a := mul_le_mul_of_nonneg_right hab.le hpos
      _ < b * Real.log b := mul_lt_mul_of_pos_left hlog (by linarith)
  exact hmono.injOn hx hL (he.trans hL'.symm)

theorem OMA.solution : type_of% @OMA.S_oeis_a030797.main := by
  intro x hx _
  have hIV := intermediate_value_Icc (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
    (f := fun t : ℝ => t * Real.log t)
    (continuous_id.continuousOn.mul (Real.continuousOn_log.mono fun t ht => by
      have := ht.1
      simp
      linarith))
  obtain ⟨L, hLB, hLV⟩ := hIV (show (1 : ℝ) ∈ Set.Icc (1 * Real.log 1)
      (Real.exp 1 * Real.log (Real.exp 1)) by
      simp [Real.one_le_exp])
  change L * Real.log L = 1 at hLV
  have hLge : 1 ≤ L := hLB.1
  have hL : 1 < L := lt_of_le_of_ne hLge (by
    intro he
    simp [← he] at hLV)
  have hLower {y : ℝ} (hy : 1 ≤ y) : L ≤ step y := by
    have hy0 : 0 < y := by linarith
    have hL0 : 0 < L := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hy0 hL0)
    rw [Real.log_div hy0.ne' hL0.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hL0.le
    have hydiv : L * (y / L) = y := by field_simp
    rw [mul_sub, mul_sub, hydiv, mul_one, hLV] at hm
    unfold step
    rw [abs_of_nonneg (Real.log_nonneg hy), le_div_iff₀ (by have := Real.log_nonneg hy; linarith)]
    linarith
  have hUpper {y : ℝ} (hy : L ≤ y) : step y ≤ y := by
    have hy1 := hLge.trans hy
    have hl := Real.log_le_log (show 0 < L by linarith) hy
    have hmul := mul_le_mul hy hl (Real.log_nonneg hLge) (by linarith)
    unfold step
    have hnon := Real.log_nonneg hy1
    rw [abs_of_nonneg hnon, div_le_iff₀ (by linarith)]
    linarith
  let u := sequence x
  have usucc (n : ℕ) : u (n+1) = step (u n) := rfl
  have upos (n : ℕ) : 0 < u n := by
    induction n with
    | zero => exact hx
    | succ n ih => exact stepPos ih
  have entry : ∃ n, 1 ≤ u n := by
    by_contra! hnone
    have hm : Monotone u := monotone_nat_of_le_succ fun n =>
      (growsBelow (upos n) (hnone n).le).le.trans_eq (usucc n).symm
    have hb : BddAbove (Set.range u) := ⟨1, by rintro _ ⟨n,rfl⟩; exact (hnone n).le⟩
    let T := ⨆ n, u n
    have ht0 : 0 < T := (upos 0).trans_le (le_ciSup hb 0)
    have ht1 : T ≤ 1 := ciSup_le fun n => (hnone n).le
    have ht : Tendsto u atTop (𝓝 T) := tendsto_atTop_ciSup hm hb
    have hshift := ht.comp (tendsto_add_atTop_nat 1)
    have hstep := (stepContinuous ht0).tendsto.comp ht
    have he : step T = T := tendsto_nhds_unique
      (show Tendsto (fun n => u (n+1)) atTop (𝓝 (step T)) by
        simpa [Function.comp_def, usucc] using hstep) hshift
    exact (growsBelow ht0 ht1).ne he.symm
  obtain ⟨j,hj⟩ := entry
  let w := fun n => u (n + (j+1))
  have lw (n : ℕ) : L ≤ w n := by
    induction n with
    | zero =>
      simpa [w, usucc] using (hLower hj)
    | succ n ih =>
      have he : w (n+1) = step (w n) := by
        dsimp [w]
        rw [show n + 1 + (j+1) = n + (j+1) + 1 by omega, usucc]
      rw [he]
      exact hLower (hLge.trans ih)
  have ws (n : ℕ) : w (n+1) = step (w n) := by
    dsimp [w]
    rw [show n + 1 + (j+1) = n + (j+1) + 1 by omega, usucc]
  have hm : Antitone w := antitone_nat_of_succ_le fun n => by rw [ws]; exact hUpper (lw n)
  let T := ⨅ n, w n
  have htL : L ≤ T := le_ciInf lw
  have ht0 : 0 < T := by linarith
  have ht : Tendsto w atTop (𝓝 T) :=
    tendsto_atTop_ciInf hm ⟨L, by rintro _ ⟨n,rfl⟩; exact lw n⟩
  have hstep := (stepContinuous ht0).tendsto.comp ht
  have he : step T = T := tendsto_nhds_unique
    (show Tendsto (fun n => w (n+1)) atTop (𝓝 (step T)) by
      simpa [Function.comp_def, ws] using hstep) (ht.comp (tendsto_add_atTop_nat 1))
  have heq : T * Real.log T = 1 := by
    unfold step at he
    have hnon := Real.log_nonneg (hLge.trans htL)
    rw [abs_of_nonneg hnon, div_eq_iff (by linarith : 1 + Real.log T ≠ 0)] at he
    linarith
  have hTL := fixedUnique (hLge.trans htL) hLge heq hLV
  exact ⟨L,hL,hLV,(tendsto_add_atTop_iff_nat (j+1)).1 (hTL ▸ ht)⟩
