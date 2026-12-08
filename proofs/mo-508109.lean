import OMAStatements.S_mo_508109

namespace MO508109

open Function Set Filter Topology BigOperators

noncomputable abbrev cMap := OMA.S_mo_508109.circleMap
noncomputable abbrev slp := OMA.S_mo_508109.slope
noncomputable abbrev sProd := OMA.S_mo_508109.slopeProduct
abbrev AvoidBP := OMA.S_mo_508109.AvoidsBreakpoints

/-- Continuous strictly increasing lift of `circleMap a b` to `ℝ`. -/
noncomputable def liftF (a b x : ℝ) : ℝ :=
  (if Int.fract x ≤ 1 / 2 then 2 * (1 + b) * Int.fract x + a - b / 2
   else 2 * (1 - b) * Int.fract x + a + 3 * b / 2) + 2 * (⌊x⌋ : ℝ)

lemma liftF_add_int (a b x : ℝ) (m : ℤ) :
    liftF a b (x + m) = liftF a b x + 2 * m := by
  simp only [liftF, Int.fract_add_intCast, Int.floor_add_intCast, Int.cast_add]
  ring

lemma liftF_add_one (a b x : ℝ) : liftF a b (x + 1) = liftF a b x + 2 := by
  simpa using liftF_add_int a b x 1

lemma liftF_iter_add_int (a b : ℝ) (n : ℕ) (x : ℝ) (m : ℤ) :
    (liftF a b)^[n] (x + m) = (liftF a b)^[n] x + (2 : ℝ) ^ n * m := by
  induction n generalizing x m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, liftF_add_int]
    have h2m : (2 : ℝ) * m = ((2 * m : ℤ) : ℝ) := by push_cast; ring
    rw [h2m, ih]
    push_cast
    ring

lemma fract_liftF (a b x : ℝ) :
    Int.fract (liftF a b x) = cMap a b (Int.fract x) := by
  unfold liftF cMap OMA.S_mo_508109.circleMap
  have h2k : (2 : ℝ) * (⌊x⌋ : ℝ) = ((2 * ⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [h2k, Int.fract_add_intCast]

lemma fract_liftF_iter (a b : ℝ) (n : ℕ) (x : ℝ) :
    Int.fract ((liftF a b)^[n] x) = (cMap a b)^[n] (Int.fract x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, fract_liftF]

lemma liftF_eq_on_Icc_zero_half (a b x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    liftF a b x = 2 * (1 + b) * x + a - b / 2 := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, by linarith⟩
  have hfr : Int.fract x = x := by rw [Int.fract, hfl]; simp
  unfold liftF
  rw [hfr, hfl, if_pos h1]
  simp

lemma liftF_eq_on_Icc_half_one (a b x : ℝ) (h0 : 1 / 2 ≤ x) (h1 : x < 1) :
    liftF a b x = 2 * (1 - b) * x + a + 3 * b / 2 := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, h1⟩
  have hfr : Int.fract x = x := by rw [Int.fract, hfl]; simp
  unfold liftF
  rw [hfr, hfl]
  by_cases h : x ≤ 1 / 2
  · have hx : x = 1 / 2 := le_antisymm h h0
    rw [if_pos h, hx]; ring
  · rw [if_neg h]; simp

lemma liftF_at_one (a b : ℝ) : liftF a b 1 = a - b / 2 + 2 := by
  have := liftF_add_one a b 0
  rw [zero_add] at this
  rw [this, liftF_eq_on_Icc_zero_half a b 0 le_rfl (by norm_num)]
  ring

lemma liftF_strictMono_Icc01 {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) :
    StrictMonoOn (liftF a b) (Icc 0 1) := by
  intro x hx y hy hxy
  have hs0 : 0 < 2 * (1 + b) := by linarith
  have hs1 : 0 < 2 * (1 - b) := by linarith
  by_cases hx1 : x ≤ 1 / 2
  · by_cases hy1 : y ≤ 1 / 2
    · rw [liftF_eq_on_Icc_zero_half a b x hx.1 hx1,
          liftF_eq_on_Icc_zero_half a b y hy.1 hy1]
      nlinarith
    · have hhalf : liftF a b x ≤ liftF a b (1 / 2) := by
        rw [liftF_eq_on_Icc_zero_half a b x hx.1 hx1,
            liftF_eq_on_Icc_zero_half a b (1 / 2) (by norm_num) le_rfl]
        nlinarith
      have hhalf2 : liftF a b (1 / 2) < liftF a b y := by
        rw [liftF_eq_on_Icc_half_one a b (1 / 2) le_rfl (by norm_num)]
        by_cases hy2 : y = 1
        · subst hy2; rw [liftF_at_one]; linarith
        · rw [liftF_eq_on_Icc_half_one a b y (by linarith) (lt_of_le_of_ne hy.2 hy2)]
          nlinarith
      linarith
  · have hx2 : x < 1 := lt_of_lt_of_le hxy hy.2
    rw [liftF_eq_on_Icc_half_one a b x (by linarith) hx2]
    by_cases hy2 : y = 1
    · subst hy2; rw [liftF_at_one]; nlinarith
    · rw [liftF_eq_on_Icc_half_one a b y (by linarith) (lt_of_le_of_ne hy.2 hy2)]
      nlinarith

lemma liftF_strictMono {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) :
    StrictMono (liftF a b) := by
  intro x y hxy
  have hstep : ∀ k : ℤ, StrictMonoOn (liftF a b) (Icc (k : ℝ) (k + 1 : ℝ)) := by
    intro k u hu v hv huv
    have hu' : u - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hv' : v - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h1 := liftF_strictMono_Icc01 (a := a) hb1 hb2 hu' hv' (by linarith)
    have h2 := liftF_add_int a b (u - k) k
    have h3 := liftF_add_int a b (v - k) k
    rw [sub_add_cancel] at h2 h3
    linarith
  have hmono_int : ∀ m n : ℤ, m ≤ n → liftF a b m ≤ liftF a b n := by
    intro m n hmn
    have hm := liftF_add_int a b 0 m
    have hn := liftF_add_int a b 0 n
    rw [zero_add] at hm hn
    rw [hm, hn]
    have : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
    linarith
  set kx := ⌊x⌋
  set ky := ⌊y⌋
  have hkx1 : (kx : ℝ) ≤ x := Int.floor_le x
  have hkx2 : x < (kx : ℝ) + 1 := Int.lt_floor_add_one x
  have hky1 : (ky : ℝ) ≤ y := Int.floor_le y
  have hky2 : y < (ky : ℝ) + 1 := Int.lt_floor_add_one y
  by_cases heq : kx = ky
  · rw [heq] at hkx1 hkx2
    exact hstep ky ⟨hkx1, le_of_lt hkx2⟩ ⟨hky1, le_of_lt hky2⟩ hxy
  · have hlt : kx + 1 ≤ ky := by
      have hle : kx ≤ ky := Int.floor_mono (le_of_lt hxy)
      omega
    have h1 : liftF a b x < liftF a b ((kx : ℝ) + 1) :=
      hstep kx ⟨hkx1, le_of_lt hkx2⟩ ⟨by linarith, le_rfl⟩ hkx2
    have h2 : liftF a b ((kx : ℝ) + 1) ≤ liftF a b (ky : ℝ) := by
      have := hmono_int (kx + 1) ky hlt
      simpa using this
    have h3 : liftF a b (ky : ℝ) ≤ liftF a b y := by
      by_cases hy0 : (ky : ℝ) = y
      · rw [hy0]
      · exact le_of_lt (hstep ky ⟨le_rfl, by linarith⟩ ⟨hky1, le_of_lt hky2⟩ (lt_of_le_of_ne hky1 hy0))
    linarith

lemma liftF_continuous (a b : ℝ) : Continuous (liftF a b) := by
  have h01 : ContinuousOn (liftF a b) (Icc 0 1) := by
    have hA : ContinuousOn (liftF a b) (Icc 0 (1 / 2)) := by
      have hc : ContinuousOn (fun x => 2 * (1 + b) * x + a - b / 2) (Icc 0 (1 / 2)) :=
        (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const).continuousOn
      exact hc.congr (fun x hx => liftF_eq_on_Icc_zero_half a b x hx.1 hx.2)
    have hB : ContinuousOn (liftF a b) (Icc (1 / 2) 1) := by
      have hc : ContinuousOn (fun x => 2 * (1 - b) * x + a + 3 * b / 2) (Icc (1 / 2) 1) :=
        (((continuous_const.mul continuous_id).add continuous_const).add continuous_const).continuousOn
      refine hc.congr (fun x hx => ?_)
      by_cases hx1 : x = 1
      · subst hx1; rw [liftF_at_one]; ring
      · exact liftF_eq_on_Icc_half_one a b x hx.1 (lt_of_le_of_ne hx.2 hx1)
    have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
      ext x; simp only [mem_Icc, mem_union]; constructor
      · rintro ⟨h0, h1⟩; by_cases h : x ≤ 1 / 2; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    rw [hunion]
    exact hA.union_of_isClosed hB isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro x
  set k := ⌊x⌋
  have hshift : ∀ m : ℤ, ContinuousOn (liftF a b) (Icc (m : ℝ) ((m + 1 : ℤ) : ℝ)) := by
    intro m
    have hc : ContinuousOn (fun y => liftF a b (y - (m : ℝ)) + 2 * (m : ℝ))
        (Icc (m : ℝ) ((m + 1 : ℤ) : ℝ)) := by
      have hsub : ContinuousOn (fun y : ℝ => y - (m : ℝ)) (Icc (m : ℝ) ((m + 1 : ℤ) : ℝ)) :=
        (continuous_id.sub continuous_const).continuousOn
      have hmaps : MapsTo (fun y : ℝ => y - (m : ℝ)) (Icc (m : ℝ) ((m + 1 : ℤ) : ℝ)) (Icc 0 1) := by
        intro y hy; simp only [mem_Icc] at hy ⊢; push_cast at hy ⊢; constructor <;> linarith
      exact (h01.comp hsub hmaps).add continuousOn_const
    refine hc.congr (fun y _ => ?_)
    have := liftF_add_int a b (y - m) m
    rw [sub_add_cancel] at this
    exact this
  have h1 : ContinuousOn (liftF a b) (Icc ((k - 1 : ℤ) : ℝ) (k : ℝ)) := by
    simpa [sub_add_cancel] using hshift (k - 1)
  have h2 : ContinuousOn (liftF a b) (Icc (k : ℝ) ((k + 1 : ℤ) : ℝ)) := hshift k
  have h12 : ContinuousOn (liftF a b) (Icc ((k - 1 : ℤ) : ℝ) ((k + 1 : ℤ) : ℝ)) := by
    have hunion : Icc ((k - 1 : ℤ) : ℝ) ((k + 1 : ℤ) : ℝ) =
        Icc ((k - 1 : ℤ) : ℝ) (k : ℝ) ∪ Icc (k : ℝ) ((k + 1 : ℤ) : ℝ) := by
      ext y; simp only [mem_Icc, mem_union]; push_cast; constructor
      · rintro ⟨hl, hr⟩; by_cases h : y ≤ k; exact Or.inl ⟨hl, h⟩; exact Or.inr ⟨by linarith, hr⟩
      · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> constructor <;> linarith
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  refine h12.continuousAt (Icc_mem_nhds ?_ ?_)
  · push_cast; linarith [Int.floor_le x]
  · push_cast; exact Int.lt_floor_add_one x

lemma liftF_sub_two_mul_bound (a b x : ℝ) :
    |liftF a b x - 2 * x| ≤ |a| + 5 * |b| / 2 + 2 := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have heq : liftF a b x - 2 * x =
      (if Int.fract x ≤ 1 / 2 then 2 * b * Int.fract x + a - b / 2
       else -2 * b * Int.fract x + a + 3 * b / 2) := by
    unfold liftF
    split_ifs <;> linarith
  rw [heq]
  split_ifs with h
  · calc |2 * b * Int.fract x + a - b / 2|
        = |a + b * (2 * Int.fract x - 1 / 2)| := by ring_nf
      _ ≤ |a| + |b * (2 * Int.fract x - 1 / 2)| := abs_add_le _ _
      _ = |a| + |b| * |2 * Int.fract x - 1 / 2| := by rw [abs_mul]
      _ ≤ |a| + |b| * (5 / 2) := by
          have : |2 * Int.fract x - 1 / 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg b]
      _ ≤ |a| + 5 * |b| / 2 + 2 := by linarith
  · calc |-2 * b * Int.fract x + a + 3 * b / 2|
        = |a + b * (3 / 2 - 2 * Int.fract x)| := by ring_nf
      _ ≤ |a| + |b * (3 / 2 - 2 * Int.fract x)| := abs_add_le _ _
      _ = |a| + |b| * |3 / 2 - 2 * Int.fract x| := by rw [abs_mul]
      _ ≤ |a| + |b| * (5 / 2) := by
          have : |3 / 2 - 2 * Int.fract x| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg b]
      _ ≤ |a| + 5 * |b| / 2 + 2 := by linarith

lemma liftF_local_affine (a b x : ℝ) (h0 : Int.fract x ≠ 0) (h1 : Int.fract x ≠ 1 / 2) :
    ∃ δ > 0, ∀ y, |y - x| < δ →
      liftF a b y - liftF a b x = slp b (Int.fract x) * (y - x) := by
  set t := Int.fract x
  set k := ⌊x⌋
  have ht0 : 0 < t := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h0)
  have ht1 : t < 1 := Int.fract_lt_one x
  have hx : x = t + k := (Int.fract_add_floor x).symm
  by_cases hlt : t < 1 / 2
  · refine ⟨min t (1 / 2 - t), lt_min ht0 (by linarith), fun y hy => ?_⟩
    have hy1 : (k : ℝ) < y := by linarith [abs_lt.mp hy, min_le_left t (1 / 2 - t)]
    have hy2 : y < (k : ℝ) + 1 / 2 := by linarith [abs_lt.mp hy, min_le_right t (1 / 2 - t)]
    have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt hy1, by linarith⟩
    have hfr : Int.fract y = y - k := by rw [Int.fract, hfl]
    have hfr_le : Int.fract y ≤ 1 / 2 := by linarith
    have ht_le : Int.fract x ≤ 1 / 2 := le_of_lt hlt
    unfold liftF slp OMA.S_mo_508109.slope
    rw [if_pos hfr_le, if_pos ht_le, if_pos hlt, hfl, hfr]
    have hyx : y - x = (y - k) - t := by linarith
    change 2 * (1 + b) * (y - ↑k) + a - b / 2 + 2 * ↑k -
        (2 * (1 + b) * t + a - b / 2 + 2 * ↑k) = 2 * (1 + b) * (y - x)
    rw [hyx]; ring
  · have hgt : 1 / 2 < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
    refine ⟨min (t - 1 / 2) (1 - t), lt_min (by linarith) (by linarith), fun y hy => ?_⟩
    have hy1 : (k : ℝ) + 1 / 2 < y := by linarith [abs_lt.mp hy, min_le_left (t - 1 / 2) (1 - t)]
    have hy2 : y < (k : ℝ) + 1 := by linarith [abs_lt.mp hy, min_le_right (t - 1 / 2) (1 - t)]
    have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, hy2⟩
    have hfr : Int.fract y = y - k := by rw [Int.fract, hfl]
    have hfr_nle : ¬ Int.fract y ≤ 1 / 2 := by linarith
    have ht_nle : ¬ Int.fract x ≤ 1 / 2 := by linarith
    unfold liftF slp OMA.S_mo_508109.slope
    rw [if_neg hfr_nle, if_neg ht_nle, if_neg hlt, hfl, hfr]
    have hyx : y - x = (y - k) - t := by linarith
    change 2 * (1 - b) * (y - ↑k) + a + 3 * b / 2 + 2 * ↑k -
        (2 * (1 - b) * t + a + 3 * b / 2 + 2 * ↑k) = 2 * (1 - b) * (y - x)
    rw [hyx]; ring

lemma liftF_iter_local_affine (a b : ℝ) (n : ℕ) (x : ℝ)
    (hbp : AvoidBP a b (Int.fract x)) :
    ∃ δ > 0, ∀ y, |y - x| < δ →
      (liftF a b)^[n] y - (liftF a b)^[n] x =
        sProd a b n (Int.fract x) * (y - x) := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, fun y _ => by simp [sProd, OMA.S_mo_508109.slopeProduct]⟩
  | succ n ih =>
    obtain ⟨δ1, hδ1, h1⟩ := ih
    have hbpn := hbp n
    rw [← fract_liftF_iter] at hbpn
    obtain ⟨δ2, hδ2, h2⟩ := liftF_local_affine a b ((liftF a b)^[n] x) hbpn.1 hbpn.2
    set M := |sProd a b n (Int.fract x)| + 1
    have hM : 0 < M := by positivity
    refine ⟨min δ1 (δ2 / M), lt_min hδ1 (div_pos hδ2 hM), fun y hy => ?_⟩
    have hy1 : |y - x| < δ1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y - x| < δ2 / M := lt_of_lt_of_le hy (min_le_right _ _)
    have hdiff := h1 y hy1
    have hdist : |(liftF a b)^[n] y - (liftF a b)^[n] x| < δ2 := by
      rw [hdiff, abs_mul]
      have hle : |sProd a b n (Int.fract x)| < M := by linarith
      calc |sProd a b n (Int.fract x)| * |y - x|
          ≤ M * |y - x| := mul_le_mul_of_nonneg_right (le_of_lt hle) (abs_nonneg _)
        _ < M * (δ2 / M) := mul_lt_mul_of_pos_left hy2 hM
        _ = δ2 := mul_div_cancel₀ δ2 (ne_of_gt hM)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2 _ hdist, hdiff]
    rw [fract_liftF_iter]
    change slp b ((cMap a b)^[n] (Int.fract x)) * (sProd a b n (Int.fract x) * (y - x)) =
      (∏ j ∈ Finset.range (n + 1), slp b ((cMap a b)^[j] (Int.fract x))) * (y - x)
    rw [Finset.prod_range_succ]
    change slp b ((cMap a b)^[n] (Int.fract x)) * (sProd a b n (Int.fract x) * (y - x)) =
      (sProd a b n (Int.fract x) * slp b ((cMap a b)^[n] (Int.fract x))) * (y - x)
    ring

/-- The uniform semi-conjugacy H(x) = lim_{n -> ∞} F^[n](x) / 2^n. -/
noncomputable def semiH (a b x : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => (liftF a b)^[n] x / (2 : ℝ) ^ n)

lemma semiH_approx_step (a b x : ℝ) (n : ℕ) :
    |(liftF a b)^[n + 1] x / (2 : ℝ) ^ (n + 1) - (liftF a b)^[n] x / (2 : ℝ) ^ n| ≤
      (|a| + 5 * |b| / 2 + 2) / (2 : ℝ) ^ (n + 1) := by
  have hpow : (2 : ℝ) ^ (n + 1) > 0 := by positivity
  have heq : (liftF a b)^[n + 1] x / (2 : ℝ) ^ (n + 1) - (liftF a b)^[n] x / (2 : ℝ) ^ n =
      (liftF a b ((liftF a b)^[n] x) - 2 * (liftF a b)^[n] x) / (2 : ℝ) ^ (n + 1) := by
    rw [Function.iterate_succ_apply', pow_succ]
    field_simp
  rw [heq, abs_div, abs_of_pos hpow]
  exact div_le_div_of_nonneg_right (liftF_sub_two_mul_bound a b _) (le_of_lt hpow)

lemma semiH_tendsto (a b x : ℝ) :
    Tendsto (fun n : ℕ => (liftF a b)^[n] x / (2 : ℝ) ^ n) atTop (𝓝 (semiH a b x)) := by
  set M := |a| + 5 * |b| / 2 + 2
  have hcauchy : CauchySeq (fun n : ℕ => (liftF a b)^[n] x / (2 : ℝ) ^ n) := by
    refine cauchySeq_of_le_geometric (1 / 2) (M / 2) (by norm_num) (fun n => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    calc |(liftF a b)^[n + 1] x / (2 : ℝ) ^ (n + 1) - (liftF a b)^[n] x / (2 : ℝ) ^ n|
        ≤ M / (2 : ℝ) ^ (n + 1) := semiH_approx_step a b x n
      _ = M / 2 * (1 / 2) ^ n := by rw [pow_succ, one_div, inv_pow]; ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  unfold semiH
  rwa [hL.limUnder_eq]

lemma semiH_approx_dist (a b x : ℝ) (n : ℕ) :
    |(liftF a b)^[n] x / (2 : ℝ) ^ n - semiH a b x| ≤
      (|a| + 5 * |b| / 2 + 2) / (2 : ℝ) ^ n := by
  set M := |a| + 5 * |b| / 2 + 2
  have hstep : ∀ k, dist ((liftF a b)^[k] x / (2 : ℝ) ^ k)
      ((liftF a b)^[k + 1] x / (2 : ℝ) ^ (k + 1)) ≤ (M / 2) * (1 / 2) ^ k := by
    intro k
    rw [Real.dist_eq, abs_sub_comm]
    calc |(liftF a b)^[k + 1] x / (2 : ℝ) ^ (k + 1) - (liftF a b)^[k] x / (2 : ℝ) ^ k|
        ≤ M / (2 : ℝ) ^ (k + 1) := semiH_approx_step a b x k
      _ = M / 2 * (1 / 2) ^ k := by rw [pow_succ, one_div, inv_pow]; ring
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2) (M / 2) (by norm_num) hstep (semiH_tendsto a b x) n
  rw [Real.dist_eq] at h
  have hrhs : M / 2 * (1 / 2) ^ n / (1 - 1 / 2) = M / (2 : ℝ) ^ n := by
    rw [one_div, inv_pow]; ring
  linarith

lemma semiH_continuous (a b : ℝ) : Continuous (semiH a b) := by
  set M := |a| + 5 * |b| / 2 + 2
  have hu : TendstoUniformly (fun n x => (liftF a b)^[n] x / (2 : ℝ) ^ n) (semiH a b) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => M / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => M * (1 / 2 : ℝ) ^ n) atTop (𝓝 (M * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M
      rw [mul_zero] at h0
      exact h0.congr (fun n => by rw [one_div, inv_pow]; ring)
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn x
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (semiH_approx_dist a b x n) hn
  refine hu.continuous (Frequently.of_forall fun n => ?_)
  exact ((liftF_continuous a b).iterate n).div_const _

lemma semiH_mono (a : ℝ) {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) : Monotone (semiH a b) := by
  intro x y hxy
  refine le_of_tendsto_of_tendsto (semiH_tendsto a b x) (semiH_tendsto a b y) ?_
  refine Eventually.of_forall fun n => ?_
  have h1 : (liftF a b)^[n] x ≤ (liftF a b)^[n] y := (liftF_strictMono hb1 hb2).monotone.iterate n hxy
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma semiH_add_int (a b x : ℝ) (m : ℤ) :
    semiH a b (x + m) = semiH a b x + m := by
  have h1 := semiH_tendsto a b (x + m)
  have h2 : Tendsto (fun n : ℕ => (liftF a b)^[n] x / (2 : ℝ) ^ n + m) atTop (𝓝 (semiH a b x + m)) :=
    (semiH_tendsto a b x).add tendsto_const_nhds
  have heq : (fun n : ℕ => (liftF a b)^[n] (x + m) / (2 : ℝ) ^ n) =
      (fun n : ℕ => (liftF a b)^[n] x / (2 : ℝ) ^ n + m) := by
    ext n
    rw [liftF_iter_add_int]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma semiH_liftF (a b x : ℝ) : semiH a b (liftF a b x) = 2 * semiH a b x := by
  have h1 := semiH_tendsto a b (liftF a b x)
  have h2 : Tendsto (fun n : ℕ => 2 * ((liftF a b)^[n + 1] x / (2 : ℝ) ^ (n + 1))) atTop
      (𝓝 (2 * semiH a b x)) :=
    ((semiH_tendsto a b x).comp (tendsto_add_atTop_nat 1)).const_mul 2
  have heq : (fun n : ℕ => (liftF a b)^[n] (liftF a b x) / (2 : ℝ) ^ n) =
      (fun n : ℕ => 2 * ((liftF a b)^[n + 1] x / (2 : ℝ) ^ (n + 1))) := by
    ext n
    rw [← Function.iterate_succ_apply, pow_succ]
    field_simp
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma semiH_liftF_iter (a b : ℝ) (n : ℕ) (x : ℝ) :
    semiH a b ((liftF a b)^[n] x) = (2 : ℝ) ^ n * semiH a b x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', semiH_liftF, ih, pow_succ]
    ring

lemma semiH_surjective (a b : ℝ) : Function.Surjective (semiH a b) := by
  intro y
  have h0 : ∃ n : ℤ, semiH a b n ≤ y := by
    use ⌊y - semiH a b 0⌋
    have := semiH_add_int a b 0 ⌊y - semiH a b 0⌋
    rw [zero_add] at this
    rw [this]
    linarith [Int.floor_le (y - semiH a b 0)]
  have h1 : ∃ m : ℤ, y ≤ semiH a b m := by
    use ⌈y - semiH a b 0⌉
    have := semiH_add_int a b 0 ⌈y - semiH a b 0⌉
    rw [zero_add] at this
    rw [this]
    linarith [Int.le_ceil (y - semiH a b 0)]
  obtain ⟨n, hn⟩ := h0
  obtain ⟨m, hm⟩ := h1
  by_cases hnm : (n : ℝ) ≤ m
  · have hmem : y ∈ Icc (semiH a b n) (semiH a b m) := ⟨hn, hm⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hnm (semiH_continuous a b).continuousOn hmem
    exact ⟨x, hx⟩
  · have hmem : y ∈ Icc (semiH a b m) (semiH a b n) := by
      have : semiH a b m ≤ semiH a b n := by
        have h1' := semiH_add_int a b 0 m
        have h2' := semiH_add_int a b 0 n
        rw [zero_add] at h1' h2'
        linarith
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (le_of_not_ge hnm) (semiH_continuous a b).continuousOn hmem
    exact ⟨x, hx⟩

/-- For any periodic point p of doubling, its fiber under semiH is a singleton (assuming H1). -/
lemma semiH_periodic_fiber_singleton {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    {p : ℝ} {q : ℕ} (hq : 0 < q) {k : ℤ} (hp : (2 : ℝ) ^ q * p = p + k) :
    ∃! x : ℝ, semiH a b x = p := by
  set S : Set ℝ := {x : ℝ | semiH a b x = p}
  obtain ⟨x0, hx0⟩ := semiH_surjective a b p
  have hne : S.Nonempty := ⟨x0, hx0⟩
  have hbddB : BddBelow S := by
    refine ⟨x0 - 1, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := semiH_mono a hb1 hb2 (le_of_lt hlt)
    have h2 := semiH_add_int a b x0 (-1)
    rw [show x0 + ((-1 : ℤ) : ℝ) = x0 - 1 by push_cast; ring] at h2
    push_cast at h2
    have hx' : semiH a b x = p := hx
    linarith
  have hbddA : BddAbove S := by
    refine ⟨x0 + 1, fun x hx => ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 := semiH_mono a hb1 hb2 (le_of_lt hgt)
    have h2 := semiH_add_int a b x0 1
    push_cast at h2
    have hx' : semiH a b x = p := hx
    linarith
  have hcl : IsClosed S := isClosed_eq (semiH_continuous a b) continuous_const
  set u := sInf S
  set v := sSup S
  have huS : u ∈ S := hcl.csInf_mem hne hbddB
  have hvS : v ∈ S := hcl.csSup_mem hne hbddA
  have huv : u ≤ v := le_trans (csInf_le hbddB hx0) (le_csSup hbddA hx0)
  have hlt_u : ∀ x < u, semiH a b x < p := by
    intro x hxu
    have hle : semiH a b x ≤ p := huS ▸ semiH_mono a hb1 hb2 (le_of_lt hxu)
    refine lt_of_le_of_ne hle (fun heq => ?_)
    exact not_lt_of_ge (csInf_le hbddB heq) hxu
  have hgt_v : ∀ x > v, p < semiH a b x := by
    intro x hxv
    have hle : p ≤ semiH a b x := hvS ▸ semiH_mono a hb1 hb2 (le_of_lt hxv)
    refine lt_of_le_of_ne hle (fun heq => ?_)
    exact not_lt_of_ge (le_csSup hbddA heq.symm) hxv
  have hFu : (liftF a b)^[q] u = u + k := by
    have hH : semiH a b ((liftF a b)^[q] u - k) = p := by
      have h1 := semiH_add_int a b ((liftF a b)^[q] u - k) k
      rw [sub_add_cancel, semiH_liftF_iter, huS, hp] at h1
      linarith
    have hge : u + k ≤ (liftF a b)^[q] u := by
      have : u ≤ (liftF a b)^[q] u - k := csInf_le hbddB hH
      linarith
    have hle : (liftF a b)^[q] u ≤ u + k := by
      by_contra hgt
      push Not at hgt
      have hcont := ((liftF_continuous a b).iterate q).continuousAt (x := u)
      have hmem : Ioi (u + (k : ℝ)) ∈ 𝓝 ((liftF a b)^[q] u) := Ioi_mem_nhds hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hmem)
      have hx : u - δ / 2 ∈ Metric.ball u δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show u - δ / 2 - u = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hFx : u + k < (liftF a b)^[q] (u - δ / 2) := hball hx
      have hH1 : p + k ≤ semiH a b ((liftF a b)^[q] (u - δ / 2)) := by
        have := semiH_mono a hb1 hb2 (le_of_lt hFx)
        rw [semiH_add_int, huS] at this
        exact this
      have hH2 : semiH a b ((liftF a b)^[q] (u - δ / 2)) < p + k := by
        rw [semiH_liftF_iter, ← hp]
        exact mul_lt_mul_of_pos_left (hlt_u (u - δ / 2) (by linarith)) (by positivity)
      linarith
    linarith
  have hFv : (liftF a b)^[q] v = v + k := by
    have hH : semiH a b ((liftF a b)^[q] v - k) = p := by
      have h1 := semiH_add_int a b ((liftF a b)^[q] v - k) k
      rw [sub_add_cancel, semiH_liftF_iter, hvS, hp] at h1
      linarith
    have hle : (liftF a b)^[q] v ≤ v + k := by
      have : (liftF a b)^[q] v - k ≤ v := le_csSup hbddA hH
      linarith
    have hge : v + k ≤ (liftF a b)^[q] v := by
      by_contra hlt
      push Not at hlt
      have hcont := ((liftF_continuous a b).iterate q).continuousAt (x := v)
      have hmem : Iio (v + (k : ℝ)) ∈ 𝓝 ((liftF a b)^[q] v) := Iio_mem_nhds hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hmem)
      have hx : v + δ / 2 ∈ Metric.ball v δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show v + δ / 2 - v = δ / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hFx : (liftF a b)^[q] (v + δ / 2) < v + k := hball hx
      have hH1 : semiH a b ((liftF a b)^[q] (v + δ / 2)) ≤ p + k := by
        have := semiH_mono a hb1 hb2 (le_of_lt hFx)
        rw [semiH_add_int, hvS] at this
        exact this
      have hH2 : p + k < semiH a b ((liftF a b)^[q] (v + δ / 2)) := by
        rw [semiH_liftF_iter, ← hp]
        exact mul_lt_mul_of_pos_left (hgt_v (v + δ / 2) (by linarith)) (by positivity)
      linarith
    linarith
  have hper_of_fix : ∀ z : ℝ, (liftF a b)^[q] z = z + k →
      AvoidBP a b (Int.fract z) ∧ 1 < sProd a b q (Int.fract z) := by
    intro z hz
    refine hper (Int.fract z) ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩ q hq ?_
    change (cMap a b)^[q] (Int.fract z) = Int.fract z
    rw [← fract_liftF_iter, hz, Int.fract_add_intCast]
  have huv_eq : u = v := by
    by_contra hne_uv
    have hlt_uv : u < v := lt_of_le_of_ne huv hne_uv
    set g : ℝ → ℝ := fun x => (liftF a b)^[q] x - k - x
    have hg_cont : Continuous g := (((liftF_continuous a b).iterate q).sub continuous_const).sub continuous_id
    obtain ⟨hbpu, hslu⟩ := hper_of_fix u hFu
    obtain ⟨δu, hδu, haffu⟩ := liftF_iter_local_affine a b q u hbpu
    obtain ⟨hbpv, hslv⟩ := hper_of_fix v hFv
    obtain ⟨δv, hδv, haffv⟩ := liftF_iter_local_affine a b q v hbpv
    have hgu_pos : ∀ x, u < x → x < u + δu → 0 < g x := by
      intro x h1 h2
      have hdist : |x - u| < δu := abs_lt.mpr ⟨by linarith, by linarith⟩
      have ha := haffu x hdist
      have : g x = (sProd a b q (Int.fract u) - 1) * (x - u) := by
        simp only [g]; linarith
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have hgv_neg : ∀ x, v - δv < x → x < v → g x < 0 := by
      intro x h1 h2
      have hdist : |x - v| < δv := abs_lt.mpr ⟨by linarith, by linarith⟩
      have ha := haffv x hdist
      have : g x = (sProd a b q (Int.fract v) - 1) * (x - v) := by
        simp only [g]; linarith
      rw [this]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    set T : Set ℝ := {x ∈ Ioc u v | g x ≤ 0}
    have hTne : T.Nonempty := ⟨v, ⟨hlt_uv, le_rfl⟩, by simp [g, hFv]⟩
    have hTbdd : BddBelow T := ⟨u, fun x hx => le_of_lt hx.1.1⟩
    set w := sInf T
    have hw_gt_u : u < w := by
      have hle : min (u + δu) v ≤ w := by
        refine le_csInf hTne (fun x hx => ?_)
        by_contra hlt
        push Not at hlt
        have h1 : x < u + δu := lt_of_lt_of_le hlt (min_le_left _ _)
        have hpos := hgu_pos x hx.1.1 h1
        linarith [hx.2]
      have : u < min (u + δu) v := lt_min (by linarith) hlt_uv
      linarith
    have hw_lt_v : w < v := by
      set v' := max (u + (v - u) / 2) (v - δv / 2)
      have hv'1 : u < v' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hv'2 : v' < v := max_lt (by linarith) (by linarith)
      have hv'3 : v - δv < v' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hv'T : v' ∈ T := ⟨⟨hv'1, le_of_lt hv'2⟩, le_of_lt (hgv_neg v' hv'3 hv'2)⟩
      exact lt_of_le_of_lt (csInf_le hTbdd hv'T) hv'2
    have hgw_zero : g w = 0 := by
      have hle0 : g w ≤ 0 := by
        have hclT : IsClosed {x ∈ Icc u v | g x ≤ 0} :=
          isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
        have hsub : T ⊆ {x ∈ Icc u v | g x ≤ 0} := fun x hx => ⟨⟨le_of_lt hx.1.1, hx.1.2⟩, hx.2⟩
        have hw_mem : w ∈ closure T := csInf_mem_closure hTne hTbdd
        exact (hclT.closure_subset_iff.mpr hsub hw_mem).2
      have hge0 : 0 ≤ g w := by
        by_contra hlt0
        push Not at hlt0
        have hmem := hg_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt0)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
        set z := max ((u + w) / 2) (w - δ / 2)
        have hz1 : u < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hz2 : z < w := max_lt (by linarith) (by linarith)
        have hz3 : z ∈ Metric.ball w δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : w - δ / 2 ≤ z := le_max_right _ _
          constructor <;> linarith
        have hzT : z ∈ T := ⟨⟨hz1, le_of_lt (lt_trans hz2 hw_lt_v)⟩, le_of_lt (hball hz3)⟩
        exact not_lt_of_ge (csInf_le hTbdd hzT) hz2
      linarith
    have hFw : (liftF a b)^[q] w = w + k := by simp only [g] at hgw_zero; linarith
    obtain ⟨hbpw, hslw⟩ := hper_of_fix w hFw
    obtain ⟨δw, hδw, haffw⟩ := liftF_iter_local_affine a b q w hbpw
    set z := max ((u + w) / 2) (w - δw / 2)
    have hz1 : u < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hz2 : z < w := max_lt (by linarith) (by linarith)
    have hz_dist : |z - w| < δw := by
      have : w - δw / 2 ≤ z := le_max_right _ _
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hgz : g z < 0 := by
      have ha := haffw z hz_dist
      have : g z = (sProd a b q (Int.fract w) - 1) * (z - w) := by simp only [g]; linarith
      rw [this]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hzT : z ∈ T := ⟨⟨hz1, le_of_lt (lt_trans hz2 hw_lt_v)⟩, le_of_lt hgz⟩
    exact not_lt_of_ge (csInf_le hTbdd hzT) hz2
  refine ⟨u, huS, fun x hx => ?_⟩
  have h1 : u ≤ x := csInf_le hbddB hx
  have h2 : x ≤ v := le_csSup hbddA hx
  linarith

/-- Circle distance on ℝ / ℤ. -/
noncomputable def cdist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

lemma cdist_nonneg (x y : ℝ) : 0 ≤ cdist x y :=
  le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (x - y)])

lemma cdist_le_half (x y : ℝ) : cdist x y ≤ 1 / 2 := by
  unfold cdist
  by_cases h : Int.fract (x - y) ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma cdist_add_int_left (x y : ℝ) (k : ℤ) : cdist (x + k) y = cdist x y := by
  simp only [cdist, show x + (k : ℝ) - y = (x - y) + k by ring, Int.fract_add_intCast]

lemma cdist_add_int_right (x y : ℝ) (k : ℤ) : cdist x (y + k) = cdist x y := by
  have h : x - (y + (k : ℝ)) = (x - y) + ((-k : ℤ) : ℝ) := by push_cast; ring
  simp only [cdist, h, Int.fract_add_intCast]

lemma cdist_exists_int (x y : ℝ) : ∃ k : ℤ, |x - y - k| = cdist x y := by
  unfold cdist
  set f := Int.fract (x - y)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  by_cases h : f ≤ 1 - f
  · refine ⟨⌊x - y⌋, ?_⟩
    rw [min_eq_left h]
    have : x - y - (⌊x - y⌋ : ℝ) = f := rfl
    rw [this, abs_of_nonneg hf0]
  · refine ⟨⌊x - y⌋ + 1, ?_⟩
    rw [min_eq_right (le_of_not_ge h)]
    have : x - y - ((⌊x - y⌋ + 1 : ℤ) : ℝ) = -(1 - f) := by
      have : f = x - y - (⌊x - y⌋ : ℝ) := rfl
      push_cast; linarith
    rw [this, abs_neg, abs_of_pos (by linarith)]

lemma cdist_le_abs_sub_int (x y : ℝ) (k : ℤ) : cdist x y ≤ |x - y - k| := by
  have h1 : cdist x y = cdist (x - y - k) 0 := by
    have : cdist x y = cdist (x - y) 0 := by simp [cdist]
    rw [this]
    have h2 := cdist_add_int_left (x - y - k) 0 k
    rw [sub_add_cancel] at h2
    exact h2
  rw [h1]
  set z := x - y - k
  have hhalf := cdist_le_half z 0
  by_cases hz : 0 ≤ z
  · by_cases hlt1 : z < 1
    · unfold cdist; simp only [sub_zero]
      have hfr : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz, hlt1⟩
      rw [hfr, abs_of_nonneg hz]
      exact min_le_left _ _
    · rw [abs_of_nonneg hz]; linarith
  · by_cases hgt1 : -1 < z
    · unfold cdist; simp only [sub_zero]
      have hfl : ⌊z⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hfr : Int.fract z = z + 1 := by rw [Int.fract, hfl]; push_cast; ring
      rw [hfr, abs_of_neg (lt_of_not_ge hz)]
      exact le_trans (min_le_right _ _) (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hz)]; linarith

lemma cdist_le_abs_sub (x y : ℝ) : cdist x y ≤ |x - y| := by
  simpa using cdist_le_abs_sub_int x y 0

lemma cdist_comm (x y : ℝ) : cdist x y = cdist y x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := cdist_exists_int y x
    calc cdist x y ≤ |x - y - (-k : ℤ)| := cdist_le_abs_sub_int x y (-k)
      _ = |y - x - k| := by push_cast; rw [← abs_neg]; ring_nf
      _ = cdist y x := hk
  · obtain ⟨k, hk⟩ := cdist_exists_int x y
    calc cdist y x ≤ |y - x - (-k : ℤ)| := cdist_le_abs_sub_int y x (-k)
      _ = |x - y - k| := by push_cast; rw [← abs_neg]; ring_nf
      _ = cdist x y := hk

lemma cdist_triangle (x y z : ℝ) : cdist x z ≤ cdist x y + cdist y z := by
  obtain ⟨k1, hk1⟩ := cdist_exists_int x y
  obtain ⟨k2, hk2⟩ := cdist_exists_int y z
  calc cdist x z ≤ |x - z - ((k1 + k2 : ℤ) : ℝ)| := cdist_le_abs_sub_int x z (k1 + k2)
    _ = |(x - y - k1) + (y - z - k2)| := by push_cast; ring_nf
    _ ≤ |x - y - k1| + |y - z - k2| := abs_add_le _ _
    _ = cdist x y + cdist y z := by rw [hk1, hk2]

lemma cdist_eq_zero_iff (x y : ℝ) : cdist x y = 0 ↔ ∃ k : ℤ, x - y = k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := cdist_exists_int x y
    rw [h, abs_eq_zero] at hk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have h1 := cdist_le_abs_sub_int x y k
    rw [hk, sub_self, abs_zero] at h1
    exact le_antisymm h1 (cdist_nonneg x y)

lemma cdist_double_le (x y : ℝ) : cdist (2 * x) (2 * y) ≤ 2 * cdist x y := by
  obtain ⟨k, hk⟩ := cdist_exists_int x y
  calc cdist (2 * x) (2 * y) ≤ |2 * x - 2 * y - ((2 * k : ℤ) : ℝ)| := cdist_le_abs_sub_int _ _ (2 * k)
    _ = 2 * |x - y - k| := by
        push_cast
        rw [show 2 * x - 2 * y - 2 * (k : ℝ) = 2 * (x - y - k) by ring, abs_mul,
            abs_of_pos (by norm_num)]
    _ = 2 * cdist x y := by rw [hk]

lemma cdist_pow_double_le (d : ℕ) (x y : ℝ) :
    cdist ((2 : ℝ) ^ d * x) ((2 : ℝ) ^ d * y) ≤ (2 : ℝ) ^ d * cdist x y := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact le_trans (cdist_double_le _ _) (mul_le_mul_of_nonneg_left ih (by norm_num))

lemma arc_congr_of_abs_sub_lt {α β θ θ' : ℝ}
    (h1 : |θ' - θ| < cdist θ α) (h2 : |θ' - θ| < cdist θ β) :
    (0 < Int.fract (θ' - α) ∧ Int.fract (θ' - α) < β - α) ↔
    (0 < Int.fract (θ - α) ∧ Int.fract (θ - α) < β - α) := by
  set k := ⌊θ - α⌋
  have hk1 : (k : ℝ) ≤ θ - α := Int.floor_le (θ - α)
  have hk2 : θ - α < (k : ℝ) + 1 := Int.lt_floor_add_one (θ - α)
  have hd1 : cdist θ α ≤ θ - α - k := by
    have := cdist_le_abs_sub_int θ α k
    rw [abs_of_nonneg (by linarith)] at this
    exact this
  have hd2 : cdist θ α ≤ (k : ℝ) + 1 - (θ - α) := by
    have := cdist_le_abs_sub_int θ α (k + 1)
    push_cast at this
    rw [show θ - α - ((k : ℝ) + 1) = -((k : ℝ) + 1 - (θ - α)) by ring, abs_neg,
        abs_of_pos (by linarith)] at this
    exact this
  have hθ'1 : α + k < θ' := by linarith [abs_lt.mp h1]
  have hθ'2 : θ' < α + k + 1 := by linarith [abs_lt.mp h1]
  have hθ1 : α + k < θ := by linarith [abs_nonneg (θ' - θ)]
  have hfl' : ⌊θ' - α⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hfr : Int.fract (θ - α) = θ - α - k := rfl
  have hfr' : Int.fract (θ' - α) = θ' - α - k := by rw [Int.fract, hfl']
  have hpos : 0 < Int.fract (θ - α) := by linarith
  have hpos' : 0 < Int.fract (θ' - α) := by linarith
  have hdb : cdist θ β ≤ |θ - β - k| := cdist_le_abs_sub_int θ β k
  have hside : θ' < β + k ↔ θ < β + k := by
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have : |θ - β - k| = θ - β - k := abs_of_nonneg (by linarith)
      linarith [abs_lt.mp h2]
    · intro hlt
      by_contra hge
      push Not at hge
      have : |θ - β - k| = β + k - θ := by
        rw [show θ - β - k = -(β + k - θ) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith [abs_lt.mp h2]
  constructor
  · intro ⟨_, hr⟩
    exact ⟨hpos, by linarith [hside.mp (by linarith)]⟩
  · intro ⟨_, hr⟩
    exact ⟨hpos', by linarith [hside.mpr (by linarith)]⟩

/-- α = semiH a b 0 and β = semiH a b (1/2) satisfy α + 1/2 ≤ β ≤ α + 1. -/
lemma semiH_zero_lt_half (a : ℝ) {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) :
    semiH a b 0 + 1 / 2 ≤ semiH a b (1 / 2) := by
  have hF : liftF a b 0 + 1 ≤ liftF a b (1 / 2) := by
    rw [liftF_eq_on_Icc_zero_half a b 0 le_rfl (by norm_num),
        liftF_eq_on_Icc_zero_half a b (1 / 2) (by norm_num) le_rfl]
    linarith
  have hH := semiH_mono a hb1 hb2 hF
  have hadd := semiH_add_int a b (liftF a b 0) 1
  push_cast at hadd
  rw [hadd, semiH_liftF, semiH_liftF] at hH
  linarith

lemma semiH_half_le_zero_add_one (a : ℝ) {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) :
    semiH a b (1 / 2) ≤ semiH a b 0 + 1 := by
  have h1 := semiH_mono a hb1 hb2 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h2 := semiH_add_int a b 0 1
  rw [zero_add] at h2
  push_cast at h2
  linarith

/-- Neither α = semiH a b 0 nor β = semiH a b (1/2) is periodic under doubling (by H1). -/
lemma semiH_breakpoints_not_periodic {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x) :
    (∀ q : ℕ, 0 < q → ∀ k : ℤ, (2 : ℝ) ^ q * semiH a b 0 ≠ semiH a b 0 + k) ∧
    (∀ q : ℕ, 0 < q → ∀ k : ℤ, (2 : ℝ) ^ q * semiH a b (1 / 2) ≠ semiH a b (1 / 2) + k) := by
  have aux : ∀ c : ℝ, c ∈ Ico (0 : ℝ) 1 → (c = 0 ∨ c = 1 / 2) →
      ∀ q : ℕ, 0 < q → ∀ k : ℤ, (2 : ℝ) ^ q * semiH a b c ≠ semiH a b c + k := by
    intro c hc hbp_c q hq k hpeq
    obtain ⟨u, hu, huniq⟩ := semiH_periodic_fiber_singleton hb1 hb2 hper hq hpeq
    have hcu : c = u := huniq c rfl
    subst hcu
    have hFc : (liftF a b)^[q] c = c + k := by
      have hH : semiH a b ((liftF a b)^[q] c - k) = semiH a b c := by
        have h1 := semiH_add_int a b ((liftF a b)^[q] c - k) k
        rw [sub_add_cancel, semiH_liftF_iter, hpeq] at h1
        linarith
      have := huniq ((liftF a b)^[q] c - k) hH
      linarith
    have hper_c : IsPeriodicPt (cMap a b) q c := by
      change (cMap a b)^[q] c = c
      have hfr : Int.fract c = c := Int.fract_eq_self.mpr hc
      rw [← hfr, ← fract_liftF_iter, hFc, Int.fract_add_intCast]
    have h0 := (hper c hc q hq hper_c).1 0
    simp only [Function.iterate_zero, id_eq] at h0
    rcases hbp_c with rfl | rfl
    · exact h0.1 rfl
    · exact h0.2 rfl
  exact ⟨aux 0 ⟨le_rfl, by norm_num⟩ (Or.inl rfl),
         aux (1 / 2) ⟨by norm_num, by norm_num⟩ (Or.inr rfl)⟩

/-- Degenerate case β = α + 1 gives immediate uniform expansion. -/
lemma expand_of_semiH_half_eq {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    (heq : semiH a b (1 / 2) = semiH a b 0 + 1) :
    ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧
      ∀ x ∈ Ico (0 : ℝ) 1, AvoidBP a b x →
        ∀ n : ℕ, C * lam ^ n ≤ sProd a b n x := by
  set s0 := 2 * (1 + b)
  set s1 := 2 * (1 - b)
  have hs0 : 1 < s0 := by linarith
  have hs1 : 0 < s1 := by linarith
  have hs1_le : s1 ≤ s0 := by linarith
  have hnotp := (semiH_breakpoints_not_periodic hb1 hb2 hper).2
  have hconst : ∀ y ∈ Ico (1 / 2 : ℝ) 1, semiH a b y = semiH a b (1 / 2) := by
    intro y hy
    have h1 := semiH_mono a hb1 hb2 hy.1
    have h2 := semiH_mono a hb1 hb2 (le_of_lt hy.2)
    have h3 := semiH_add_int a b 0 1
    rw [zero_add] at h3; push_cast at h3
    linarith
  have hvisit : ∀ x ∈ Ico (0 : ℝ) 1, ∀ j1 j2 : ℕ, j1 < j2 →
      ¬ (1 / 2 ≤ (cMap a b)^[j1] x ∧ 1 / 2 ≤ (cMap a b)^[j2] x) := by
    intro x hx j1 j2 hlt ⟨h1, h2⟩
    have hfrx : Int.fract x = x := Int.fract_eq_self.mpr hx
    set y1 := (liftF a b)^[j1] x
    set y2 := (liftF a b)^[j2] x
    have hf1 : Int.fract y1 = (cMap a b)^[j1] x := by rw [fract_liftF_iter, hfrx]
    have hf2 : Int.fract y2 = (cMap a b)^[j2] x := by rw [fract_liftF_iter, hfrx]
    have hH1 : semiH a b y1 = semiH a b (1 / 2) + ⌊y1⌋ := by
      have hm := hconst (Int.fract y1) ⟨by linarith, Int.fract_lt_one y1⟩
      have ha := semiH_add_int a b (Int.fract y1) ⌊y1⌋
      rw [Int.fract_add_floor] at ha
      linarith
    have hH2 : semiH a b y2 = semiH a b (1 / 2) + ⌊y2⌋ := by
      have hm := hconst (Int.fract y2) ⟨by linarith, Int.fract_lt_one y2⟩
      have ha := semiH_add_int a b (Int.fract y2) ⌊y2⌋
      rw [Int.fract_add_floor] at ha
      linarith
    have hrel : semiH a b y2 = (2 : ℝ) ^ (j2 - j1) * semiH a b y1 := by
      have hiter : y2 = (liftF a b)^[j2 - j1] y1 := by
        simp only [y1, y2, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      rw [hiter, semiH_liftF_iter]
    rw [hH1, hH2] at hrel
    have hpeq : (2 : ℝ) ^ (j2 - j1) * semiH a b (1 / 2) =
        semiH a b (1 / 2) + ((⌊y2⌋ - (2 : ℤ) ^ (j2 - j1) * ⌊y1⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    exact hnotp (j2 - j1) (Nat.sub_pos_of_lt hlt) _ hpeq
  refine ⟨s1 / s0, s0, div_pos hs1 (by linarith), hs0, fun x hx _ n => ?_⟩
  have hprod : (s1 / s0) * s0 ^ n ≤ ∏ j ∈ Finset.range n, slp b ((cMap a b)^[j] x) := by
    by_cases hex : ∃ j0 ∈ Finset.range n, ¬ ((cMap a b)^[j0] x < 1 / 2)
    · obtain ⟨j0, hj0, hge0⟩ := hex
      have hge0' : 1 / 2 ≤ (cMap a b)^[j0] x := not_lt.mp hge0
      have hother : ∀ j ∈ (Finset.range n).erase j0, slp b ((cMap a b)^[j] x) = s0 := by
        intro j hj
        have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
        have hlt : (cMap a b)^[j] x < 1 / 2 := by
          by_contra hge
          push Not at hge
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact hvisit x hx j j0 h1 ⟨hge, hge0'⟩
          · exact hvisit x hx j0 j h2 ⟨hge0', hge⟩
        unfold slp OMA.S_mo_508109.slope
        rw [if_pos hlt]
      rw [← Finset.mul_prod_erase _ _ hj0, Finset.prod_congr rfl hother, Finset.prod_const]
      have hcard : ((Finset.range n).erase j0).card = n - 1 := by
        rw [Finset.card_erase_of_mem hj0, Finset.card_range]
      rw [hcard]
      have hsj0 : slp b ((cMap a b)^[j0] x) = s1 := by
        unfold slp OMA.S_mo_508109.slope
        rw [if_neg hge0]
      rw [hsj0]
      have hn1 : 1 ≤ n := by
        have := Finset.mem_range.mp hj0; omega
      have hpow : s0 ^ n = s0 * s0 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      rw [hpow]
      have hs0ne : s0 ≠ 0 := by linarith
      field_simp
      exact le_rfl
    · push Not at hex
      have hall : ∀ j ∈ Finset.range n, slp b ((cMap a b)^[j] x) = s0 := by
        intro j hj
        unfold slp OMA.S_mo_508109.slope
        rw [if_pos (hex j hj)]
      rw [Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_range]
      have hle : s1 / s0 ≤ 1 := (div_le_one (by linarith)).mpr hs1_le
      nlinarith [pow_pos (by linarith : (0 : ℝ) < s0) n]
  exact hprod

/-- Lower-semicontinuous step potential on ℝ (1-periodic). -/
noncomputable def phi (b α β θ : ℝ) : ℝ :=
  if 0 < Int.fract (θ - α) ∧ Int.fract (θ - α) < β - α
  then Real.log (2 * (1 + b))
  else Real.log (2 * (1 - b))

noncomputable def birkhoff (b α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, phi b α β ((2 : ℝ) ^ j * θ)

lemma phi_add_int (b α β θ : ℝ) (k : ℤ) : phi b α β (θ + k) = phi b α β θ := by
  simp only [phi, show θ + (k : ℝ) - α = (θ - α) + k by ring, Int.fract_add_intCast]

lemma birkhoff_add_int (b α β : ℝ) (n : ℕ) (θ : ℝ) (k : ℤ) :
    birkhoff b α β n (θ + k) = birkhoff b α β n θ := by
  unfold birkhoff
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h : (2 : ℝ) ^ j * (θ + k) = (2 : ℝ) ^ j * θ + (((2 : ℤ) ^ j * k : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, phi_add_int]

lemma birkhoff_add (b α β : ℝ) (m n : ℕ) (θ : ℝ) :
    birkhoff b α β (m + n) θ = birkhoff b α β m θ + birkhoff b α β n ((2 : ℝ) ^ m * θ) := by
  unfold birkhoff
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [pow_add]; ring_nf

lemma phi_lsc {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) (_hαβ : α < β) (hβα : β < α + 1) :
    LowerSemicontinuous (phi b α β) := by
  intro θ c hc
  set s0 := 2 * (1 + b)
  set s1 := 2 * (1 - b)
  have hlog_lt : Real.log s1 < Real.log s0 := Real.log_lt_log (by linarith) (by linarith)
  by_cases hcs1 : c < Real.log s1
  · refine Eventually.of_forall (fun y => ?_)
    dsimp only
    unfold phi
    split_ifs <;> linarith
  · have hU : 0 < Int.fract (θ - α) ∧ Int.fract (θ - α) < β - α := by
      unfold phi at hc
      split_ifs at hc with h
      · exact h
      · linarith
    set k := ⌊θ - α⌋
    have hfr : Int.fract (θ - α) = θ - α - k := rfl
    have hθ1 : α + k < θ := by linarith [hU.1]
    have hθ2 : θ < β + k := by linarith [hU.2]
    have hmem : Ioo (α + k) (β + k) ∈ 𝓝 θ := Ioo_mem_nhds hθ1 hθ2
    filter_upwards [hmem] with y hy
    have hfl : ⌊y - α⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfry : Int.fract (y - α) = y - α - k := by rw [Int.fract, hfl]
    have hUy : 0 < Int.fract (y - α) ∧ Int.fract (y - α) < β - α := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    unfold phi at hc ⊢
    rw [if_pos hU] at hc
    rw [if_pos hUy]
    exact hc

lemma birkhoff_lsc {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) (hαβ : α < β) (hβα : β < α + 1)
    (n : ℕ) : LowerSemicontinuous (birkhoff b α β n) := by
  induction n with
  | zero =>
    unfold birkhoff; simp only [Finset.range_zero, Finset.sum_empty]
    exact lowerSemicontinuous_const
  | succ n ih =>
    have heq : birkhoff b α β (n + 1) =
        fun θ => birkhoff b α β n θ + phi b α β ((2 : ℝ) ^ n * θ) := by
      ext θ; unfold birkhoff; rw [Finset.sum_range_succ]
    rw [heq]
    have hterm : LowerSemicontinuous (fun θ => phi b α β ((2 : ℝ) ^ n * θ)) := by
      intro θ c hc
      have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ n * x) θ :=
        (continuous_const.mul continuous_id).continuousAt
      exact hcont.eventually (phi_lsc hb1 hb2 hαβ hβα ((2 : ℝ) ^ n * θ) c hc)
    exact ih.add hterm

lemma phi_le_log_slope {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    phi b (semiH a b 0) (semiH a b (1 / 2)) (semiH a b x) ≤ Real.log (slp b x) := by
  set α := semiH a b 0
  set β := semiH a b (1 / 2)
  have hs0 : 0 < 2 * (1 + b) := by linarith
  have hs1 : 0 < 2 * (1 - b) := by linarith
  have hlog_le : Real.log (2 * (1 - b)) ≤ Real.log (2 * (1 + b)) :=
    Real.log_le_log hs1 (by linarith)
  by_cases hlt : x < 1 / 2
  · simp only [slp, OMA.S_mo_508109.slope, hlt, ↓reduceIte, phi]
    split_ifs <;> linarith
  · have hge : 1 / 2 ≤ x := not_lt.mp hlt
    have hH1 : β ≤ semiH a b x := semiH_mono a hb1 hb2 hge
    have hH2 : semiH a b x ≤ α + 1 := by
      have := semiH_mono a hb1 hb2 (le_of_lt hx.2)
      have h1 := semiH_add_int a b 0 1
      rw [zero_add] at h1; push_cast at h1
      linarith
    have hαβ : α < β := by linarith [semiH_zero_lt_half a hb1 hb2]
    have hnotU : ¬ (0 < Int.fract (semiH a b x - α) ∧ Int.fract (semiH a b x - α) < β - α) := by
      intro ⟨hpos, hltU⟩
      by_cases heq1 : semiH a b x = α + 1
      · rw [heq1, show α + 1 - α = (1 : ℤ) by push_cast; ring, Int.fract_intCast] at hpos
        linarith
      · have hfl : ⌊semiH a b x - α⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [lt_of_le_of_ne hH2 heq1]⟩
        have hfr : Int.fract (semiH a b x - α) = semiH a b x - α := by rw [Int.fract, hfl]; simp
        linarith
    simp only [slp, OMA.S_mo_508109.slope, hlt, ↓reduceIte, phi, hnotU]
    exact le_rfl

lemma birkhoff_le_log_sProd {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (n : ℕ) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    birkhoff b (semiH a b 0) (semiH a b (1 / 2)) n (semiH a b x) ≤
      Real.log (sProd a b n x) := by
  have hfrx : Int.fract x = x := Int.fract_eq_self.mpr hx
  have hpos_j : ∀ j : ℕ, 0 < slp b ((cMap a b)^[j] x) := by
    intro j; unfold slp OMA.S_mo_508109.slope; split_ifs <;> linarith
  unfold sProd OMA.S_mo_508109.slopeProduct
  rw [Real.log_prod (fun j _ => ne_of_gt (hpos_j j))]
  unfold birkhoff
  refine Finset.sum_le_sum (fun j _ => ?_)
  set y := (liftF a b)^[j] x
  have hfy : Int.fract y = (cMap a b)^[j] x := by rw [fract_liftF_iter, hfrx]
  have hHy : semiH a b (Int.fract y) = (2 : ℝ) ^ j * semiH a b x - ⌊y⌋ := by
    have h1 := semiH_add_int a b (Int.fract y) ⌊y⌋
    rw [Int.fract_add_floor, semiH_liftF_iter] at h1
    linarith
  have hphi_eq : phi b (semiH a b 0) (semiH a b (1 / 2)) ((2 : ℝ) ^ j * semiH a b x) =
      phi b (semiH a b 0) (semiH a b (1 / 2)) (semiH a b (Int.fract y)) := by
    have := phi_add_int b (semiH a b 0) (semiH a b (1 / 2)) (semiH a b (Int.fract y)) ⌊y⌋
    rw [show semiH a b (Int.fract y) + (⌊y⌋ : ℝ) = (2 : ℝ) ^ j * semiH a b x by linarith] at this
    exact this
  rw [hphi_eq, ← hfy]
  exact phi_le_log_slope hb1 hb2 (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩

lemma phi_eq_log_slope_of_cdist_pos {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (h1 : cdist (semiH a b x) (semiH a b 0) ≠ 0)
    (h2 : cdist (semiH a b x) (semiH a b (1 / 2)) ≠ 0) :
    phi b (semiH a b 0) (semiH a b (1 / 2)) (semiH a b x) = Real.log (slp b x) := by
  set α := semiH a b 0
  set β := semiH a b (1 / 2)
  by_cases hlt : x < 1 / 2
  · have hH1 : α ≤ semiH a b x := semiH_mono a hb1 hb2 hx.1
    have hH2 : semiH a b x ≤ β := semiH_mono a hb1 hb2 (le_of_lt hlt)
    have hne1 : semiH a b x ≠ α := by
      intro heq; apply h1; rw [cdist_eq_zero_iff]; exact ⟨0, by simp [heq]⟩
    have hne2 : semiH a b x ≠ β := by
      intro heq; apply h2; rw [cdist_eq_zero_iff]; exact ⟨0, by simp [heq]⟩
    have hlt1 : α < semiH a b x := lt_of_le_of_ne hH1 (Ne.symm hne1)
    have hlt2 : semiH a b x < β := lt_of_le_of_ne hH2 hne2
    have hβα : β ≤ α + 1 := semiH_half_le_zero_add_one a hb1 hb2
    have hfl : ⌊semiH a b x - α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    have hfr : Int.fract (semiH a b x - α) = semiH a b x - α := by rw [Int.fract, hfl]; simp
    have hU : 0 < Int.fract (semiH a b x - α) ∧ Int.fract (semiH a b x - α) < β - α :=
      ⟨by linarith, by linarith⟩
    simp only [phi, hU, and_self, ↓reduceIte, slp, OMA.S_mo_508109.slope, hlt]
  · have hge : 1 / 2 ≤ x := not_lt.mp hlt
    have hH1 : β ≤ semiH a b x := semiH_mono a hb1 hb2 hge
    have hH2 : semiH a b x ≤ α + 1 := by
      have := semiH_mono a hb1 hb2 (le_of_lt hx.2)
      have h' := semiH_add_int a b 0 1
      rw [zero_add] at h'; push_cast at h'
      linarith
    have hαβ : α < β := by linarith [semiH_zero_lt_half a hb1 hb2]
    have hnotU : ¬ (0 < Int.fract (semiH a b x - α) ∧ Int.fract (semiH a b x - α) < β - α) := by
      intro ⟨hpos, hltU⟩
      by_cases heq1 : semiH a b x = α + 1
      · rw [heq1, show α + 1 - α = (1 : ℤ) by push_cast; ring, Int.fract_intCast] at hpos
        linarith
      · have hfl : ⌊semiH a b x - α⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith [lt_of_le_of_ne hH2 heq1]⟩
        have hfr : Int.fract (semiH a b x - α) = semiH a b x - α := by rw [Int.fract, hfl]; simp
        linarith
    simp only [phi, hnotU, ↓reduceIte, slp, OMA.S_mo_508109.slope, hlt]

/-- Uniform expansion follows immediately if birkhoff n0 is uniformly bounded below by δ > 0. -/
lemma expand_of_pos_birkhoff {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    {n0 : ℕ} (hn0 : 0 < n0) {δ : ℝ} (hδ : 0 < δ)
    (hinf : ∀ θ : ℝ, δ ≤ birkhoff b (semiH a b 0) (semiH a b (1 / 2)) n0 θ) :
    ∃ C lam : ℝ, 0 < C ∧ 1 < lam ∧
      ∀ x ∈ Ico (0 : ℝ) 1, AvoidBP a b x →
        ∀ n : ℕ, C * lam ^ n ≤ sProd a b n x := by
  set α := semiH a b 0
  set β := semiH a b (1 / 2)
  have hs1 : 0 < 2 * (1 - b) := by linarith
  have hs1_le1 : 2 * (1 - b) ≤ 1 := by linarith
  have hlog_s1_le0 : Real.log (2 * (1 - b)) ≤ 0 := Real.log_nonpos (le_of_lt hs1) hs1_le1
  have hphi_ge : ∀ θ : ℝ, Real.log (2 * (1 - b)) ≤ phi b α β θ := by
    intro θ; unfold phi; split_ifs
    · exact Real.log_le_log hs1 (by linarith)
    · exact le_rfl
  have hbirk_mul : ∀ q : ℕ, ∀ θ : ℝ, (q : ℝ) * δ ≤ birkhoff b α β (q * n0) θ := by
    intro q
    induction q with
    | zero => intro θ; simp [birkhoff]
    | succ q ih =>
      intro θ
      rw [Nat.succ_mul, birkhoff_add]
      have h1 := ih θ
      have h2 := hinf ((2 : ℝ) ^ (q * n0) * θ)
      push_cast; linarith
  have hbirk_ge : ∀ n : ℕ, ∀ θ : ℝ,
      (δ / (n0 : ℝ)) * (n : ℝ) - (δ - (n0 : ℝ) * Real.log (2 * (1 - b))) ≤
        birkhoff b α β n θ := by
    intro n θ
    set q := n / n0
    set r := n % n0
    have hqr : q * n0 + r = n := by rw [mul_comm]; exact Nat.div_add_mod n n0
    have hr_lt : r < n0 := Nat.mod_lt n hn0
    have h1 := hbirk_mul q θ
    have h2 : (r : ℝ) * Real.log (2 * (1 - b)) ≤ birkhoff b α β r ((2 : ℝ) ^ (q * n0) * θ) := by
      unfold birkhoff
      calc (r : ℝ) * Real.log (2 * (1 - b))
          = ∑ _ ∈ Finset.range r, Real.log (2 * (1 - b)) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hphi_ge _)
    have hr_ge : (n0 : ℝ) * Real.log (2 * (1 - b)) ≤ (r : ℝ) * Real.log (2 * (1 - b)) := by
      have : (r : ℝ) ≤ (n0 : ℝ) := Nat.cast_le.mpr (le_of_lt hr_lt)
      nlinarith
    have hq_ge : (n : ℝ) / (n0 : ℝ) - 1 ≤ (q : ℝ) := by
      have h1' : (q : ℝ) * (n0 : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hqr
      have h2' : (r : ℝ) ≤ (n0 : ℝ) := Nat.cast_le.mpr (le_of_lt hr_lt)
      have hn0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
      rw [sub_le_iff_le_add, div_le_iff₀ hn0_pos]
      nlinarith
    have hqd : (δ / (n0 : ℝ)) * (n : ℝ) - δ ≤ (q : ℝ) * δ := by
      have hn0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr hn0
      have : ((n : ℝ) / (n0 : ℝ) - 1) * δ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right hq_ge (le_of_lt hδ)
      have heq : ((n : ℝ) / (n0 : ℝ) - 1) * δ = (δ / (n0 : ℝ)) * (n : ℝ) - δ := by field_simp
      linarith
    have hadd := birkhoff_add b α β (q * n0) r θ
    rw [hqr] at hadd
    linarith
  set C := Real.exp (-(δ - (n0 : ℝ) * Real.log (2 * (1 - b))))
  set lam := Real.exp (δ / (n0 : ℝ))
  refine ⟨C, lam, Real.exp_pos _, Real.one_lt_exp_iff.mpr (div_pos hδ (Nat.cast_pos.mpr hn0)),
    fun x hx _ n => ?_⟩
  have hspos : 0 < sProd a b n x := by
    unfold sProd OMA.S_mo_508109.slopeProduct
    refine Finset.prod_pos (fun j _ => ?_)
    unfold OMA.S_mo_508109.slope; split_ifs <;> linarith
  have hlog := le_trans (hbirk_ge n (semiH a b x)) (birkhoff_le_log_sProd hb1 hb2 n x hx)
  have hcl : C * lam ^ n = Real.exp ((δ / (n0 : ℝ)) * (n : ℝ) - (δ - (n0 : ℝ) * Real.log (2 * (1 - b)))) := by
    simp only [C, lam, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [hcl]
  calc Real.exp ((δ / (n0 : ℝ)) * (n : ℝ) - (δ - (n0 : ℝ) * Real.log (2 * (1 - b))))
      ≤ Real.exp (Real.log (sProd a b n x)) := Real.exp_le_exp.mpr hlog
    _ = sProd a b n x := Real.exp_log hspos

/-- birkhoff n takes only finitely many values (at most n + 1). -/
lemma birkhoff_mem_finset (b α β : ℝ) (n : ℕ) (θ : ℝ) :
    ∃ k ≤ n, birkhoff b α β n θ =
      (k : ℝ) * Real.log (2 * (1 + b)) + ((n - k : ℕ) : ℝ) * Real.log (2 * (1 - b)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [birkhoff]⟩
  | succ n ih =>
    obtain ⟨k, hk, hval⟩ := ih
    have hstep : birkhoff b α β (n + 1) θ = birkhoff b α β n θ + phi b α β ((2 : ℝ) ^ n * θ) := by
      unfold birkhoff; rw [Finset.sum_range_succ]
    rw [hstep, hval]
    unfold phi
    split_ifs
    · refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub]; push_cast; ring
    · refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]; push_cast; ring

lemma birkhoff_pos_implies_uniform (b α β : ℝ) (n : ℕ)
    (hpos : ∀ θ : ℝ, 0 < birkhoff b α β n θ) :
    ∃ δ > 0, ∀ θ : ℝ, δ ≤ birkhoff b α β n θ := by
  set vals := (Finset.range (n + 1)).image
    (fun k : ℕ => (k : ℝ) * Real.log (2 * (1 + b)) + ((Nat.sub n k : ℕ) : ℝ) * Real.log (2 * (1 - b)))
  set V := vals.filter (fun v => 0 < v)
  have hmem : ∀ θ : ℝ, birkhoff b α β n θ ∈ V := by
    intro θ
    obtain ⟨k, hk, hval⟩ := birkhoff_mem_finset b α β n θ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hval.symm⟩, hpos θ⟩
  have hVne : V.Nonempty := ⟨birkhoff b α β n 0, hmem 0⟩
  refine ⟨V.min' hVne, (Finset.mem_filter.mp (Finset.min'_mem V hVne)).2, fun θ => Finset.min'_le V _ (hmem θ)⟩

/-- If every n > 0 admits θ with birkhoff n θ ≤ 0, there exists θ* with birkhoff k θ* ≤ K for all k. -/
lemma exists_bounded_birkhoff {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hαβ : α < β) (hβα : β < α + 1)
    (hneg : ∀ n : ℕ, 0 < n → ∃ θ : ℝ, birkhoff b α β n θ ≤ 0) :
    ∃ θ : ℝ, ∃ K : ℝ, ∀ k : ℕ, birkhoff b α β k θ ≤ K := by
  have hs1 : 0 < 2 * (1 - b) := by linarith
  have hphi_lb : ∀ θ : ℝ, Real.log (2 * (1 - b)) ≤ phi b α β θ := by
    intro θ; unfold phi; split_ifs
    · exact Real.log_le_log hs1 (by linarith)
    · exact le_rfl
  have hbirk_lb : ∀ n : ℕ, ∀ θ : ℝ, (n : ℝ) * Real.log (2 * (1 - b)) ≤ birkhoff b α β n θ := by
    intro n θ; unfold birkhoff
    calc (n : ℝ) * Real.log (2 * (1 - b))
        = ∑ _ ∈ Finset.range n, Real.log (2 * (1 - b)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hphi_lb _)
  set m : ℕ → ℝ := fun n => sInf (birkhoff b α β n '' Icc (0 : ℝ) 1)
  have hne : ∀ n, (birkhoff b α β n '' Icc (0 : ℝ) 1).Nonempty := fun n =>
    ⟨birkhoff b α β n 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : ∀ n, BddBelow (birkhoff b α β n '' Icc (0 : ℝ) 1) := by
    intro n; refine ⟨(n : ℝ) * Real.log (2 * (1 - b)), ?_⟩
    rintro _ ⟨θ, _, rfl⟩; exact hbirk_lb n θ
  have hm_le : ∀ n θ, m n ≤ birkhoff b α β n θ := by
    intro n θ
    have hfr : Int.fract θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, le_of_lt (Int.fract_lt_one θ)⟩
    have heq : birkhoff b α β n θ = birkhoff b α β n (Int.fract θ) := by
      have := birkhoff_add_int b α β n (Int.fract θ) ⌊θ⌋
      rw [Int.fract_add_floor] at this
      exact this
    rw [heq]
    exact csInf_le (hbdd n) ⟨Int.fract θ, hfr, rfl⟩
  have extract_limit : ∀ (seq : ℕ → ℝ) (K : ℝ),
      (∀ N, seq N ∈ Icc (0 : ℝ) 1) →
      (∀ N k, k ≤ N → birkhoff b α β k (seq N) ≤ K) →
      ∃ θ : ℝ, ∀ k : ℕ, birkhoff b α β k θ ≤ K := by
    intro seq K hmem hle
    obtain ⟨θ, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hmem
    refine ⟨θ, fun k => ?_⟩
    by_contra hgt
    push Not at hgt
    have hlsc := birkhoff_lsc hb1 hb2 hαβ hβα k θ K hgt
    have hev := hφ_tend.eventually hlsc
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    have hle_phi : k ≤ φ (max M k) := le_trans (le_max_right M k) (hφ_mono.id_le _)
    have h1 : K < birkhoff b α β k (seq (φ (max M k))) := hM (max M k) (le_max_left M k)
    have h2 := hle (φ (max M k)) k hle_phi
    linarith
  by_cases hA : ∃ C : ℝ, ∀ n : ℕ, -C ≤ m n
  · obtain ⟨C, hC⟩ := hA
    have hseq : ∀ N : ℕ, ∃ θ ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, birkhoff b α β k θ ≤ C := by
      intro N
      by_cases hN0 : N = 0
      · subst hN0
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun k hk => ?_⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        have hC0 : -C ≤ m 0 := hC 0
        have hm0 : m 0 = 0 := by
          have : birkhoff b α β 0 '' Icc (0 : ℝ) 1 = {0} := by
            ext y
            simp only [mem_image, mem_singleton_iff, birkhoff, Finset.range_zero, Finset.sum_empty]
            exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
          simp [m, this]
        simp only [birkhoff, Finset.range_zero, Finset.sum_empty]
        linarith
      · obtain ⟨θ0, hθ0⟩ := hneg N (Nat.pos_of_ne_zero hN0)
        refine ⟨Int.fract θ0, ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩, fun k hk => ?_⟩
        have hadd := birkhoff_add b α β k (N - k) (Int.fract θ0)
        rw [Nat.add_sub_of_le hk] at hadd
        have hNle : birkhoff b α β N (Int.fract θ0) ≤ 0 := by
          have := birkhoff_add_int b α β N (Int.fract θ0) ⌊θ0⌋
          rw [Int.fract_add_floor] at this
          linarith
        have htail : -C ≤ birkhoff b α β (N - k) ((2 : ℝ) ^ k * Int.fract θ0) :=
          le_trans (hC (N - k)) (hm_le (N - k) _)
        linarith
    choose seq hmem hle using hseq
    obtain ⟨θ, hθ⟩ := extract_limit seq C hmem hle
    exact ⟨θ, C, hθ⟩
  · push Not at hA
    have hseq : ∀ N : ℕ, ∃ θ ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, birkhoff b α β k θ ≤ 0 := by
      intro N
      by_cases hN0 : N = 0
      · subst hN0
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun k hk => ?_⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; simp [birkhoff]
      · set B := (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN0) m
        obtain ⟨nN, hnN⟩ := hA (1 - B)
        have hlt : m nN < B - 1 := by linarith
        rw [csInf_lt_iff (hbdd nN) (hne nN)] at hlt
        obtain ⟨_, ⟨y, _, rfl⟩, hy⟩ := hlt
        have hne_rng : (Finset.range (nN + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        obtain ⟨kN, hkN_mem, hkN_max⟩ :=
          Finset.exists_max_image (Finset.range (nN + 1)) (fun k => birkhoff b α β k y) hne_rng
        have hkN_le : kN ≤ nN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkN_mem)
        have hkN_nonneg : 0 ≤ birkhoff b α β kN y := by
          have := hkN_max 0 (Finset.mem_range.mpr (Nat.succ_pos _))
          simpa [birkhoff] using this
        have hrem_ge : N ≤ nN - kN := by
          by_contra hlt_rem
          push Not at hlt_rem
          have hB_le : B ≤ m (nN - kN) := Finset.inf'_le m (Finset.mem_range.mpr hlt_rem)
          have hadd := birkhoff_add b α β kN (nN - kN) y
          rw [Nat.add_sub_of_le hkN_le] at hadd
          have h1 := hm_le (nN - kN) ((2 : ℝ) ^ kN * y)
          linarith
        refine ⟨Int.fract ((2 : ℝ) ^ kN * y),
          ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩, fun k hk => ?_⟩
        have hkn : kN + k ≤ nN := by omega
        have heq_fr : birkhoff b α β k (Int.fract ((2 : ℝ) ^ kN * y)) =
            birkhoff b α β k ((2 : ℝ) ^ kN * y) := by
          have := birkhoff_add_int b α β k (Int.fract ((2 : ℝ) ^ kN * y)) ⌊(2 : ℝ) ^ kN * y⌋
          rw [Int.fract_add_floor] at this
          exact this.symm
        rw [heq_fr]
        have hadd := birkhoff_add b α β kN k y
        have hmax := hkN_max (kN + k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
        linarith
    choose seq hmem hle using hseq
    obtain ⟨θ, hθ⟩ := extract_limit seq 0 hmem hle
    exact ⟨θ, 0, hθ⟩

lemma sProd_periodic_mul (a b : ℝ) (d t : ℕ) (x : ℝ)
    (hper : IsPeriodicPt (cMap a b) d x) :
    sProd a b (d * t) x = (sProd a b d x) ^ t := by
  induction t with
  | zero => simp [sProd, OMA.S_mo_508109.slopeProduct]
  | succ t ih =>
    rw [Nat.mul_succ, pow_succ]
    unfold sProd OMA.S_mo_508109.slopeProduct at ih ⊢
    rw [Finset.prod_range_add, ih]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hiter : (cMap a b)^[d * t + j] x = (cMap a b)^[j] x := by
      rw [add_comm, Function.iterate_add_apply, hper.mul_const t]
    rw [hiter]

lemma birkhoff_eq_log_sProd_periodic {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    {p : ℝ} {q : ℕ} (hq : 0 < q) {k : ℤ} (hp : (2 : ℝ) ^ q * p = p + k)
    {x : ℝ} (hxH : semiH a b x = p) :
    birkhoff b (semiH a b 0) (semiH a b (1 / 2)) q p =
      Real.log (sProd a b q (Int.fract x)) := by
  set α := semiH a b 0
  set β := semiH a b (1 / 2)
  have hnotp := semiH_breakpoints_not_periodic hb1 hb2 hper
  have hpos_j : ∀ j : ℕ, 0 < slp b ((cMap a b)^[j] (Int.fract x)) := by
    intro j; unfold slp OMA.S_mo_508109.slope; split_ifs <;> linarith
  unfold sProd OMA.S_mo_508109.slopeProduct
  rw [Real.log_prod (fun j _ => ne_of_gt (hpos_j j))]
  unfold birkhoff
  refine Finset.sum_congr rfl (fun j _ => ?_)
  set y := (liftF a b)^[j] x
  have hfy : Int.fract y = (cMap a b)^[j] (Int.fract x) := fract_liftF_iter a b j x
  have hHy : semiH a b (Int.fract y) = (2 : ℝ) ^ j * p - ⌊y⌋ := by
    have h1 := semiH_add_int a b (Int.fract y) ⌊y⌋
    rw [Int.fract_add_floor, semiH_liftF_iter, hxH] at h1
    linarith
  have hphi_eq : phi b α β ((2 : ℝ) ^ j * p) = phi b α β (semiH a b (Int.fract y)) := by
    have := phi_add_int b α β (semiH a b (Int.fract y)) ⌊y⌋
    rw [show semiH a b (Int.fract y) + (⌊y⌋ : ℝ) = (2 : ℝ) ^ j * p by linarith] at this
    exact this
  have hper_j : (2 : ℝ) ^ q * ((2 : ℝ) ^ j * p) = (2 : ℝ) ^ j * p + (((2 : ℤ) ^ j * k : ℤ) : ℝ) := by
    push_cast
    calc (2 : ℝ) ^ q * ((2 : ℝ) ^ j * p) = (2 : ℝ) ^ j * ((2 : ℝ) ^ q * p) := by ring
      _ = (2 : ℝ) ^ j * (p + k) := by rw [hp]
      _ = (2 : ℝ) ^ j * p + (2 : ℝ) ^ j * k := by ring
  have hne_α : cdist (semiH a b (Int.fract y)) α ≠ 0 := by
    intro h0
    rw [cdist_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hα_eq : (2 : ℝ) ^ j * p = α + ((m + ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have hα_per : (2 : ℝ) ^ q * α = α + (((2 : ℤ) ^ j * k - ((2 : ℤ) ^ q - 1) * (m + ⌊y⌋) : ℤ) : ℝ) := by
      rw [hα_eq] at hper_j; push_cast at hper_j ⊢; linear_combination hper_j
    exact hnotp.1 q hq _ hα_per
  have hne_β : cdist (semiH a b (Int.fract y)) β ≠ 0 := by
    intro h0
    rw [cdist_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hβ_eq : (2 : ℝ) ^ j * p = β + ((m + ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have hβ_per : (2 : ℝ) ^ q * β = β + (((2 : ℤ) ^ j * k - ((2 : ℤ) ^ q - 1) * (m + ⌊y⌋) : ℤ) : ℝ) := by
      rw [hβ_eq] at hper_j; push_cast at hper_j ⊢; linear_combination hper_j
    exact hnotp.2 q hq _ hβ_per
  rw [hphi_eq, ← hfy]
  exact phi_eq_log_slope_of_cdist_pos hb1 hb2 (Int.fract y) ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ hne_α hne_β

lemma periodic_birkhoff_pos {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    {p : ℝ} {q : ℕ} (hq : 0 < q) {k : ℤ} (hp : (2 : ℝ) ^ q * p = p + k) :
    0 < birkhoff b (semiH a b 0) (semiH a b (1 / 2)) q p := by
  obtain ⟨x, hxH, huniq⟩ := semiH_periodic_fiber_singleton hb1 hb2 hper hq hp
  have hFx : (liftF a b)^[q] x = x + k := by
    have h1 := semiH_add_int a b ((liftF a b)^[q] x - k) k
    rw [sub_add_cancel, semiH_liftF_iter, hxH, hp] at h1
    have := huniq ((liftF a b)^[q] x - k) (by linarith)
    linarith
  have hpx : IsPeriodicPt (cMap a b) q (Int.fract x) := by
    change (cMap a b)^[q] (Int.fract x) = Int.fract x
    rw [← fract_liftF_iter, hFx, Int.fract_add_intCast]
  have hgt := (hper (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ q hq hpx).2
  rw [birkhoff_eq_log_sProd_periodic hb1 hb2 hper hq hp hxH]
  exact Real.log_pos hgt

lemma periodic_birkhoff_ge_R {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    {R : ℝ} {N : ℕ}
    (hR : ∀ n ≥ N, ∀ x ∈ Ico (0 : ℝ) 1, 0 < n → minimalPeriod (cMap a b) x = n →
      Real.exp R ≤ sProd a b n x)
    {p : ℝ} {q : ℕ} (hq : 0 < q) {k : ℤ} (hp : (2 : ℝ) ^ q * p = p + k)
    (hno_short : ∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * p ≠ p + m) :
    R ≤ birkhoff b (semiH a b 0) (semiH a b (1 / 2)) q p := by
  obtain ⟨x, hxH, huniq⟩ := semiH_periodic_fiber_singleton hb1 hb2 hper hq hp
  have hFx : (liftF a b)^[q] x = x + k := by
    have h1 := semiH_add_int a b ((liftF a b)^[q] x - k) k
    rw [sub_add_cancel, semiH_liftF_iter, hxH, hp] at h1
    have := huniq ((liftF a b)^[q] x - k) (by linarith)
    linarith
  have hpx : IsPeriodicPt (cMap a b) q (Int.fract x) := by
    change (cMap a b)^[q] (Int.fract x) = Int.fract x
    rw [← fract_liftF_iter, hFx, Int.fract_add_intCast]
  set d := minimalPeriod (cMap a b) (Int.fract x)
  have hd_pos : 0 < d := hpx.minimalPeriod_pos hq
  have hd_dvd : d ∣ q := hpx.minimalPeriod_dvd
  have hd_ge_N : N ≤ d := by
    by_contra hlt
    push Not at hlt
    have hpd : (cMap a b)^[d] (Int.fract x) = Int.fract x :=
      Function.iterate_minimalPeriod (f := cMap a b) (x := Int.fract x)
    rw [← fract_liftF_iter] at hpd
    have hfl : (liftF a b)^[d] x - x = ((⌊(liftF a b)^[d] x⌋ - ⌊x⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor ((liftF a b)^[d] x)
      have h2 := Int.fract_add_floor x
      push_cast; linarith
    have hFd : (liftF a b)^[d] x = x + ((⌊(liftF a b)^[d] x⌋ - ⌊x⌋ : ℤ) : ℝ) := by linarith
    have hH := congrArg (semiH a b) hFd
    rw [semiH_liftF_iter, semiH_add_int, hxH] at hH
    exact hno_short d hd_pos hlt _ hH
  have hpd_per : IsPeriodicPt (cMap a b) d (Int.fract x) :=
    Function.isPeriodicPt_minimalPeriod (cMap a b) (Int.fract x)
  have hgt1 : 1 < sProd a b d (Int.fract x) :=
    (hper (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ d hd_pos hpd_per).2
  have hexpR : Real.exp R ≤ sProd a b d (Int.fract x) :=
    hR d hd_ge_N (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ hd_pos rfl
  obtain ⟨t, ht⟩ := hd_dvd
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp at ht; omega
    · exact htp
  have hpow : sProd a b d (Int.fract x) ≤ sProd a b q (Int.fract x) := by
    rw [ht, sProd_periodic_mul a b d t (Int.fract x) hpd_per]
    exact le_self_pow₀ (le_of_lt hgt1) (by omega)
  rw [birkhoff_eq_log_sProd_periodic hb1 hb2 hper hq hp hxH]
  calc R = Real.log (Real.exp R) := (Real.log_exp R).symm
    _ ≤ Real.log (sProd a b q (Int.fract x)) :=
      Real.log_le_log (Real.exp_pos R) (le_trans hexpR hpow)

lemma exists_eta_avoiding_short_periods (N : ℕ) (z : ℝ)
    (hz : ∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * z ≠ z + m) :
    ∃ η > 0, (∀ d : ℕ, 0 < d → d < N → ((2 : ℝ) ^ d + 1) * η ≤ cdist ((2 : ℝ) ^ d * z) z) ∧
      ∀ p : ℝ, cdist p z < η →
        ∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * p ≠ p + m := by
  by_cases hN : N ≤ 1
  · exact ⟨1, zero_lt_one, fun d hd hlt => by omega, fun _ _ d hd hlt => by omega⟩
  · have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    set f : ℕ → ℝ := fun d => cdist ((2 : ℝ) ^ d * z) z / ((2 : ℝ) ^ d + 1)
    set η := (Finset.Ico 1 N).inf' hne f
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro d hd
      have hd1 : 0 < d := (Finset.mem_Ico.mp hd).1
      have hd2 : d < N := (Finset.mem_Ico.mp hd).2
      have hpos : 0 < cdist ((2 : ℝ) ^ d * z) z := by
        refine lt_of_le_of_ne (cdist_nonneg _ _) (fun heq => ?_)
        obtain ⟨m, hm⟩ := (cdist_eq_zero_iff _ _).mp heq.symm
        exact hz d hd1 hd2 m (by linarith)
      exact div_pos hpos (by positivity)
    have hlb : ∀ d : ℕ, 0 < d → d < N → ((2 : ℝ) ^ d + 1) * η ≤ cdist ((2 : ℝ) ^ d * z) z := by
      intro d hd1 hd2
      have hle : η ≤ f d := Finset.inf'_le f (Finset.mem_Ico.mpr ⟨hd1, hd2⟩)
      have hden : (0 : ℝ) < (2 : ℝ) ^ d + 1 := by positivity
      have := (le_div_iff₀ hden).mp hle
      linarith
    refine ⟨η, hη_pos, hlb, fun p hp d hd1 hd2 m hpm => ?_⟩
    have hden : (0 : ℝ) < (2 : ℝ) ^ d + 1 := by positivity
    have hmul : ((2 : ℝ) ^ d + 1) * cdist p z < cdist ((2 : ℝ) ^ d * z) z :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hp hden) (hlb d hd1 hd2)
    have h0 : cdist ((2 : ℝ) ^ d * p) p = 0 := (cdist_eq_zero_iff _ _).mpr ⟨m, by linarith⟩
    have htri : cdist ((2 : ℝ) ^ d * z) z ≤
        cdist ((2 : ℝ) ^ d * z) ((2 : ℝ) ^ d * p) + cdist ((2 : ℝ) ^ d * p) p + cdist p z := by
      have h1 := cdist_triangle ((2 : ℝ) ^ d * z) ((2 : ℝ) ^ d * p) z
      have h2 := cdist_triangle ((2 : ℝ) ^ d * p) p z
      linarith
    have hpow : cdist ((2 : ℝ) ^ d * z) ((2 : ℝ) ^ d * p) ≤ (2 : ℝ) ^ d * cdist p z := by
      rw [cdist_comm p z]; exact cdist_pow_double_le d z p
    linarith

lemma phi_sub_le {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1) (x y : ℝ) :
    phi b α β x - phi b α β y ≤ Real.log (2 * (1 + b)) - Real.log (2 * (1 - b)) := by
  have hs1 : 0 < 2 * (1 - b) := by linarith
  have hle : Real.log (2 * (1 - b)) ≤ Real.log (2 * (1 + b)) := Real.log_le_log hs1 (by linarith)
  unfold phi
  split_ifs <;> linarith

lemma close_one_block {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    {q : ℕ} (hq : 2 ≤ q) {x : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hret : cdist ((2 : ℝ) ^ q * x) x ≤ 2 * ε)
    (hint : ∀ j : ℕ, 1 ≤ j → j + 1 < q →
      ε < cdist ((2 : ℝ) ^ j * x) α ∧ ε < cdist ((2 : ℝ) ^ j * x) β) :
    ∃ (p : ℝ) (k : ℤ), (2 : ℝ) ^ q * p = p + k ∧
      cdist p x < ε ∧
      birkhoff b α β q p ≤ birkhoff b α β q x +
        2 * (Real.log (2 * (1 + b)) - Real.log (2 * (1 - b))) := by
  obtain ⟨k, hk⟩ := cdist_exists_int ((2 : ℝ) ^ q * x) x
  set E := (2 : ℝ) ^ q * x - x - k
  have hE : |E| ≤ 2 * ε := by rw [hk]; exact hret
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    linarith
  set p : ℝ := (k : ℝ) / ((2 : ℝ) ^ q - 1)
  have hper : (2 : ℝ) ^ q * p = p + k := by
    have hne : (2 : ℝ) ^ q - 1 ≠ 0 := ne_of_gt hden_pos
    simp only [p]; field_simp; ring
  have hdiff : p - x = -E / ((2 : ℝ) ^ q - 1) := by
    have hne : (2 : ℝ) ^ q - 1 ≠ 0 := ne_of_gt hden_pos
    simp only [p, E]; field_simp; ring
  have hcd : cdist p x < ε := by
    calc cdist p x ≤ |p - x| := cdist_le_abs_sub p x
      _ = |E| / ((2 : ℝ) ^ q - 1) := by rw [hdiff, abs_div, abs_neg, abs_of_pos hden_pos]
      _ ≤ (2 * ε) / 3 := by
        have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ q - 1 := by
          have : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
            calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
          linarith
        exact div_le_div₀ (by linarith) hE (by norm_num) h3
      _ < ε := by linarith
  set L := Real.log (2 * (1 + b)) - Real.log (2 * (1 - b))
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hterm : ∀ j ∈ Finset.range q,
      phi b α β ((2 : ℝ) ^ j * p) - phi b α β ((2 : ℝ) ^ j * x) ≤
        if j = 0 ∨ j = q - 1 then L else 0 := by
    intro j hj
    have hjlt : j < q := Finset.mem_range.mp hj
    by_cases hbd : j = 0 ∨ j = q - 1
    · rw [if_pos hbd]; exact phi_sub_le hb1 hb2 _ _
    · rw [if_neg hbd]
      have hj1 : 1 ≤ j := by omega
      have hj2 : j + 1 < q := by omega
      have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (q - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2q : (2 : ℝ) ^ (q - 2) * 2 < (2 : ℝ) ^ q - 1 := by
        have hq2 : (2 : ℝ) ^ (q - 2) * 4 = (2 : ℝ) ^ q := by
          have : q - 2 + 2 = q := by omega
          rw [← this, pow_add]; norm_num
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 2) := one_le_pow₀ (by norm_num)
        linarith
      have hdist : |(2 : ℝ) ^ j * p - (2 : ℝ) ^ j * x| < ε := by
        have heq : (2 : ℝ) ^ j * p - (2 : ℝ) ^ j * x = (2 : ℝ) ^ j * (p - x) := by ring
        rw [heq, abs_mul, abs_of_pos (by positivity), hdiff, abs_div, abs_neg, abs_of_pos hden_pos]
        calc (2 : ℝ) ^ j * (|E| / ((2 : ℝ) ^ q - 1))
            ≤ (2 : ℝ) ^ (q - 2) * ((2 * ε) / ((2 : ℝ) ^ q - 1)) := by
              exact mul_le_mul hpow_le (div_le_div_of_nonneg_right hE (le_of_lt hden_pos))
                (div_nonneg (abs_nonneg _) (le_of_lt hden_pos)) (by positivity)
          _ = ((2 : ℝ) ^ (q - 2) * 2 / ((2 : ℝ) ^ q - 1)) * ε := by ring
          _ < 1 * ε := by
              refine mul_lt_mul_of_pos_right ?_ hε
              exact (div_lt_one hden_pos).mpr h2q
          _ = ε := one_mul ε
      have hα := lt_trans hdist (hint j hj1 hj2).1
      have hβ := lt_trans hdist (hint j hj1 hj2).2
      have hcongr := arc_congr_of_abs_sub_lt hα hβ
      have hphi_eq : phi b α β ((2 : ℝ) ^ j * p) = phi b α β ((2 : ℝ) ^ j * x) := by
        unfold phi; simp only [hcongr]
      linarith
  have hsum : birkhoff b α β q p - birkhoff b α β q x ≤ 2 * L := by
    unfold birkhoff
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range q, (phi b α β ((2 : ℝ) ^ j * p) - phi b α β ((2 : ℝ) ^ j * x))
        ≤ ∑ j ∈ Finset.range q, (if j = 0 ∨ j = q - 1 then L else 0) :=
          Finset.sum_le_sum hterm
      _ = ∑ j ∈ (Finset.range q).filter (fun j => j = 0 ∨ j = q - 1), L := by
          rw [Finset.sum_filter]
      _ = (((Finset.range q).filter (fun j => j = 0 ∨ j = q - 1)).card : ℝ) * L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L := by
          have hsub : (Finset.range q).filter (fun j => j = 0 ∨ j = q - 1) ⊆ {0, q - 1} := by
            intro j hj; simp only [Finset.mem_filter] at hj; simp [hj.2]
          have hcard : ((Finset.range q).filter (fun j => j = 0 ∨ j = q - 1)).card ≤ 2 :=
            le_trans (Finset.card_le_card hsub) Finset.card_le_two
          have : (((Finset.range q).filter (fun j => j = 0 ∨ j = q - 1)).card : ℝ) ≤ 2 := by
            exact_mod_cast hcard
          nlinarith
  exact ⟨p, k, hper, hcd, by linarith⟩

lemma close_two_blocks {b α β : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    {q1 q2 : ℕ} (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq12 : 3 ≤ q1 + q2)
    {x1 x2 : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hret1 : cdist ((2 : ℝ) ^ q1 * x1) x2 ≤ 2 * ε)
    (hret2 : cdist ((2 : ℝ) ^ q2 * x2) x1 ≤ 2 * ε)
    (hint1 : ∀ j : ℕ, 1 ≤ j → j + 1 < q1 →
      ε < cdist ((2 : ℝ) ^ j * x1) α ∧ ε < cdist ((2 : ℝ) ^ j * x1) β)
    (hint2 : ∀ j : ℕ, 1 ≤ j → j + 1 < q2 →
      ε < cdist ((2 : ℝ) ^ j * x2) α ∧ ε < cdist ((2 : ℝ) ^ j * x2) β) :
    ∃ (p1 : ℝ) (K : ℤ), (2 : ℝ) ^ (q1 + q2) * p1 = p1 + K ∧
      cdist p1 x1 < 2 * ε ∧
      birkhoff b α β (q1 + q2) p1 ≤ birkhoff b α β q1 x1 + birkhoff b α β q2 x2 +
        4 * (Real.log (2 * (1 + b)) - Real.log (2 * (1 - b))) := by
  obtain ⟨k1, hk1⟩ := cdist_exists_int ((2 : ℝ) ^ q1 * x1) x2
  obtain ⟨k2, hk2⟩ := cdist_exists_int ((2 : ℝ) ^ q2 * x2) x1
  set E1 := (2 : ℝ) ^ q1 * x1 - x2 - k1
  set E2 := (2 : ℝ) ^ q2 * x2 - x1 - k2
  have hE1 : |E1| ≤ 2 * ε := by rw [hk1]; exact hret1
  have hE2 : |E2| ≤ 2 * ε := by rw [hk2]; exact hret2
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (q1 + q2) - 1 := by
    have : (8 : ℝ) ≤ (2 : ℝ) ^ (q1 + q2) := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (q1 + q2) := pow_le_pow_right₀ (by norm_num) hq12
    linarith
  have hden_ne : (2 : ℝ) ^ (q1 + q2) - 1 ≠ 0 := ne_of_gt hden_pos
  set p1 : ℝ := ((2 : ℝ) ^ q2 * k1 + k2) / ((2 : ℝ) ^ (q1 + q2) - 1)
  set p2 : ℝ := ((2 : ℝ) ^ q1 * k2 + k1) / ((2 : ℝ) ^ (q1 + q2) - 1)
  have hstep1 : (2 : ℝ) ^ q1 * p1 = p2 + k1 := by
    simp only [p1, p2]
    field_simp
    rw [pow_add]; ring
  have hstep2 : (2 : ℝ) ^ q2 * p2 = p1 + k2 := by
    simp only [p1, p2]
    field_simp
    rw [pow_add]; ring
  set K : ℤ := (2 : ℤ) ^ q2 * k1 + k2
  have hper : (2 : ℝ) ^ (q1 + q2) * p1 = p1 + K := by
    have hK : (K : ℝ) = (2 : ℝ) ^ q2 * k1 + k2 := by simp [K]
    rw [hK, pow_add]
    calc (2 : ℝ) ^ q1 * (2 : ℝ) ^ q2 * p1 = (2 : ℝ) ^ q2 * ((2 : ℝ) ^ q1 * p1) := by ring
      _ = (2 : ℝ) ^ q2 * (p2 + k1) := by rw [hstep1]
      _ = (2 : ℝ) ^ q2 * p2 + (2 : ℝ) ^ q2 * k1 := by ring
      _ = p1 + ((2 : ℝ) ^ q2 * k1 + k2) := by rw [hstep2]; ring
  have hdiff1 : p1 - x1 = -((2 : ℝ) ^ q2 * E1 + E2) / ((2 : ℝ) ^ (q1 + q2) - 1) := by
    simp only [p1, E1, E2]
    field_simp
    rw [pow_add]; ring
  have hdiff2 : p2 - x2 = -((2 : ℝ) ^ q1 * E2 + E1) / ((2 : ℝ) ^ (q1 + q2) - 1) := by
    simp only [p2, E1, E2]
    field_simp
    rw [pow_add]; ring
  have hbound_num1 : |(2 : ℝ) ^ q2 * E1 + E2| ≤ ((2 : ℝ) ^ q2 + 1) * (2 * ε) := by
    calc |(2 : ℝ) ^ q2 * E1 + E2| ≤ |(2 : ℝ) ^ q2 * E1| + |E2| := abs_add_le _ _
      _ = (2 : ℝ) ^ q2 * |E1| + |E2| := by rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (2 : ℝ) ^ q2 * (2 * ε) + 2 * ε := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q2]
      _ = ((2 : ℝ) ^ q2 + 1) * (2 * ε) := by ring
  have hbound_num2 : |(2 : ℝ) ^ q1 * E2 + E1| ≤ ((2 : ℝ) ^ q1 + 1) * (2 * ε) := by
    calc |(2 : ℝ) ^ q1 * E2 + E1| ≤ |(2 : ℝ) ^ q1 * E2| + |E1| := abs_add_le _ _
      _ = (2 : ℝ) ^ q1 * |E2| + |E1| := by rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (2 : ℝ) ^ q1 * (2 * ε) + 2 * ε := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q1]
      _ = ((2 : ℝ) ^ q1 + 1) * (2 * ε) := by ring
  have hcd1 : cdist p1 x1 < 2 * ε := by
    have hlt_frac : (2 : ℝ) ^ q2 + 1 < (2 : ℝ) ^ (q1 + q2) - 1 := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ q2 ≤ (2 : ℝ) ^ (q1 + q2) := by
        rw [pow_add]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ q1 := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ q1 := pow_le_pow_right₀ (by norm_num) hq1
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q2]
      have h2 : (2 : ℝ) < (2 : ℝ) ^ q2 ∨ (4 : ℝ) ≤ (2 : ℝ) ^ q1 := by
        by_cases hq2_1 : q2 = 1
        · right
          have : 2 ≤ q1 := by omega
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ q1 := pow_le_pow_right₀ (by norm_num) this
        · left
          have : 2 ≤ q2 := by omega
          calc (2 : ℝ) < (4 : ℝ) := by norm_num
            _ = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ q2 := pow_le_pow_right₀ (by norm_num) this
      rcases h2 with h2l | h2r
      · linarith
      · rw [pow_add]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ q2 := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ q2 := pow_le_pow_right₀ (by norm_num) hq2
        nlinarith
    calc cdist p1 x1 ≤ |p1 - x1| := cdist_le_abs_sub p1 x1
      _ = |(2 : ℝ) ^ q2 * E1 + E2| / ((2 : ℝ) ^ (q1 + q2) - 1) := by
          rw [hdiff1, abs_div, abs_neg, abs_of_pos hden_pos]
      _ ≤ (((2 : ℝ) ^ q2 + 1) / ((2 : ℝ) ^ (q1 + q2) - 1)) * (2 * ε) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hbound_num1 (le_of_lt hden_pos)
      _ < 1 * (2 * ε) := by
          refine mul_lt_mul_of_pos_right ?_ (by linarith)
          exact (div_lt_one hden_pos).mpr hlt_frac
      _ = 2 * ε := one_mul _
  set L := Real.log (2 * (1 + b)) - Real.log (2 * (1 - b))
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hblock : ∀ (qa qb : ℕ) (_ : 1 ≤ qa) (hqb : 1 ≤ qb) (hqab : 3 ≤ qa + qb)
      (pa xa : ℝ)
      (hpa_diff : |pa - xa| ≤ (((2 : ℝ) ^ qb + 1) * (2 * ε)) / ((2 : ℝ) ^ (qa + qb) - 1))
      (hint : ∀ j : ℕ, 1 ≤ j → j + 1 < qa →
        ε < cdist ((2 : ℝ) ^ j * xa) α ∧ ε < cdist ((2 : ℝ) ^ j * xa) β),
      birkhoff b α β qa pa - birkhoff b α β qa xa ≤ 2 * L := by
    intro qa qb _ hqb hqab pa xa hpa_diff hint
    have hden' : (0 : ℝ) < (2 : ℝ) ^ (qa + qb) - 1 := by
      have : (8 : ℝ) ≤ (2 : ℝ) ^ (qa + qb) := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (qa + qb) := pow_le_pow_right₀ (by norm_num) hqab
      linarith
    have hterm : ∀ j ∈ Finset.range qa,
        phi b α β ((2 : ℝ) ^ j * pa) - phi b α β ((2 : ℝ) ^ j * xa) ≤
          if j = 0 ∨ j = qa - 1 then L else 0 := by
      intro j hj
      have hjlt : j < qa := Finset.mem_range.mp hj
      by_cases hbd : j = 0 ∨ j = qa - 1
      · rw [if_pos hbd]; exact phi_sub_le hb1 hb2 _ _
      · rw [if_neg hbd]
        have hj1 : 1 ≤ j := by omega
        have hj2 : j + 1 < qa := by omega
        have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (qa - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hineq : (2 : ℝ) ^ (qa - 2) * ((2 : ℝ) ^ qb + 1) * 2 < (2 : ℝ) ^ (qa + qb) - 1 := by
          have hmul4 : (2 : ℝ) ^ (qa - 2) * 4 = (2 : ℝ) ^ qa := by
            have : qa - 2 + 2 = qa := by omega
            rw [← this, pow_add]; norm_num
          have hqb2 : (2 : ℝ) ≤ (2 : ℝ) ^ qb := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ qb := pow_le_pow_right₀ (by norm_num) hqb
          have hqa2 : (2 : ℝ) ≤ (2 : ℝ) ^ (qa - 2) := by
            have : 1 ≤ qa - 2 := by omega
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ (qa - 2) := pow_le_pow_right₀ (by norm_num) this
          rw [pow_add]
          nlinarith
        have hdist : |(2 : ℝ) ^ j * pa - (2 : ℝ) ^ j * xa| < ε := by
          have heq : (2 : ℝ) ^ j * pa - (2 : ℝ) ^ j * xa = (2 : ℝ) ^ j * (pa - xa) := by ring
          rw [heq, abs_mul, abs_of_pos (by positivity)]
          calc (2 : ℝ) ^ j * |pa - xa|
              ≤ (2 : ℝ) ^ (qa - 2) * ((((2 : ℝ) ^ qb + 1) * (2 * ε)) / ((2 : ℝ) ^ (qa + qb) - 1)) :=
                mul_le_mul hpow_le hpa_diff (abs_nonneg _) (by positivity)
            _ = (((2 : ℝ) ^ (qa - 2) * ((2 : ℝ) ^ qb + 1) * 2) / ((2 : ℝ) ^ (qa + qb) - 1)) * ε := by ring
            _ < 1 * ε := by
                refine mul_lt_mul_of_pos_right ?_ hε
                exact (div_lt_one hden').mpr hineq
            _ = ε := one_mul ε
        have hα := lt_trans hdist (hint j hj1 hj2).1
        have hβ := lt_trans hdist (hint j hj1 hj2).2
        have hcongr := arc_congr_of_abs_sub_lt hα hβ
        have hphi_eq : phi b α β ((2 : ℝ) ^ j * pa) = phi b α β ((2 : ℝ) ^ j * xa) := by
          unfold phi; simp only [hcongr]
        linarith
    unfold birkhoff
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range qa, (phi b α β ((2 : ℝ) ^ j * pa) - phi b α β ((2 : ℝ) ^ j * xa))
        ≤ ∑ j ∈ Finset.range qa, (if j = 0 ∨ j = qa - 1 then L else 0) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range qa).filter (fun j => j = 0 ∨ j = qa - 1)).card : ℝ) * L := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L := by
          have hsub : (Finset.range qa).filter (fun j => j = 0 ∨ j = qa - 1) ⊆ {0, qa - 1} := by
            intro j hj; simp only [Finset.mem_filter] at hj; simp [hj.2]
          have hcard : ((Finset.range qa).filter (fun j => j = 0 ∨ j = qa - 1)).card ≤ 2 :=
            le_trans (Finset.card_le_card hsub) Finset.card_le_two
          have : (((Finset.range qa).filter (fun j => j = 0 ∨ j = qa - 1)).card : ℝ) ≤ 2 := by
            exact_mod_cast hcard
          nlinarith
  have h1 : birkhoff b α β q1 p1 - birkhoff b α β q1 x1 ≤ 2 * L := by
    refine hblock q1 q2 hq1 hq2 hq12 p1 x1 ?_ hint1
    rw [hdiff1, abs_div, abs_neg, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hbound_num1 (le_of_lt hden_pos)
  have h2 : birkhoff b α β q2 p2 - birkhoff b α β q2 x2 ≤ 2 * L := by
    refine hblock q2 q1 hq2 hq1 (by omega) p2 x2 ?_ hint2
    rw [add_comm q2 q1, hdiff2, abs_div, abs_neg, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hbound_num2 (le_of_lt hden_pos)
  have hsplit : birkhoff b α β (q1 + q2) p1 = birkhoff b α β q1 p1 + birkhoff b α β q2 p2 := by
    rw [birkhoff_add, hstep1, birkhoff_add_int]
  exact ⟨p1, K, hper, hcd1, by linarith⟩

lemma close_one_block_zero_flips {b α β : ℝ}
    {q : ℕ} (hq : 1 ≤ q) {x : ℝ} {δ : ℝ} (_hδ : 0 < δ)
    (hret : cdist ((2 : ℝ) ^ q * x) x < δ)
    (havoid : ∀ j : ℕ, j < q →
      δ ≤ cdist ((2 : ℝ) ^ j * x) α ∧ δ ≤ cdist ((2 : ℝ) ^ j * x) β) :
    ∃ (p : ℝ) (k : ℤ), (2 : ℝ) ^ q * p = p + k ∧
      cdist p x < δ ∧
      birkhoff b α β q p = birkhoff b α β q x := by
  obtain ⟨k, hk⟩ := cdist_exists_int ((2 : ℝ) ^ q * x) x
  set E := (2 : ℝ) ^ q * x - x - k
  have hE : |E| < δ := by rw [hk]; exact hret
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ q - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    linarith
  set p : ℝ := (k : ℝ) / ((2 : ℝ) ^ q - 1)
  have hper : (2 : ℝ) ^ q * p = p + k := by
    have hne : (2 : ℝ) ^ q - 1 ≠ 0 := ne_of_gt hden_pos
    simp only [p]; field_simp; ring
  have hdiff : p - x = -E / ((2 : ℝ) ^ q - 1) := by
    have hne : (2 : ℝ) ^ q - 1 ≠ 0 := ne_of_gt hden_pos
    simp only [p, E]; field_simp; ring
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ q - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
    linarith
  have hcd : cdist p x < δ := by
    calc cdist p x ≤ |p - x| := cdist_le_abs_sub p x
      _ = |E| / ((2 : ℝ) ^ q - 1) := by rw [hdiff, abs_div, abs_neg, abs_of_pos hden_pos]
      _ ≤ |E| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h1le
      _ = |E| := div_one _
      _ < δ := hE
  refine ⟨p, k, hper, hcd, ?_⟩
  unfold birkhoff
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjlt : j < q := Finset.mem_range.mp hj
  have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ q - 1 := by
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
      have : q - 1 + 1 = q := by omega
      conv_rhs => rw [← this, pow_succ]
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hdist : |(2 : ℝ) ^ j * p - (2 : ℝ) ^ j * x| < δ := by
    have heq : (2 : ℝ) ^ j * p - (2 : ℝ) ^ j * x = (2 : ℝ) ^ j * (p - x) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity), hdiff, abs_div, abs_neg, abs_of_pos hden_pos]
    have hfrac : (2 : ℝ) ^ j / ((2 : ℝ) ^ q - 1) ≤ 1 := (div_le_one hden_pos).mpr hpow_le
    calc (2 : ℝ) ^ j * (|E| / ((2 : ℝ) ^ q - 1))
        = ((2 : ℝ) ^ j / ((2 : ℝ) ^ q - 1)) * |E| := by ring
      _ ≤ 1 * |E| := mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
      _ = |E| := one_mul _
      _ < δ := hE
  have hα := lt_of_lt_of_le hdist (havoid j hjlt).1
  have hβ := lt_of_lt_of_le hdist (havoid j hjlt).2
  have hcongr := arc_congr_of_abs_sub_lt hα hβ
  unfold phi; simp only [hcongr]

lemma two_state_walk_sum_ge (col : ℕ → Bool) (w : ℕ → ℝ)
    (hsame : ∀ k, col k = col (k + 1) → (2 : ℝ) ≤ w k)
    (hpair : ∀ k j, col k = true → col (k + 1) = false →
      col j = false → col (j + 1) = true → (2 : ℝ) ≤ w k + w j)
    (M : ℕ) (hclosed : col M = col 0) :
    (M : ℝ) ≤ ∑ k ∈ Finset.range M, w k := by
  set A := (Finset.range M).filter (fun k => col k = true ∧ col (k + 1) = false)
  set B := (Finset.range M).filter (fun k => col k = false ∧ col (k + 1) = true)
  set C := (Finset.range M).filter (fun k => col k = col (k + 1))
  have hbal : A.card = B.card := by
    set g : ℕ → ℤ := fun k => if col k then 1 else 0
    have htel : ∑ k ∈ Finset.range M, (g (k + 1) - g k) = g M - g 0 :=
      Finset.sum_range_sub g M
    have hzero : g M - g 0 = 0 := by simp [g, hclosed]
    have hsplit : ∑ k ∈ Finset.range M, (g (k + 1) - g k) = (B.card : ℤ) - (A.card : ℤ) := by
      have hterm : ∀ k ∈ Finset.range M,
          g (k + 1) - g k = (if col k = false ∧ col (k + 1) = true then (1 : ℤ) else 0) -
                            (if col k = true ∧ col (k + 1) = false then (1 : ℤ) else 0) := by
        intro k _
        cases h1 : col k <;> cases h2 : col (k + 1) <;> simp [g, h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
          Finset.sum_boole, Finset.sum_boole]
    omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    rw [h1.2.1] at h2; exact Bool.noConfusion h2.2.1
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [A, C, Finset.mem_filter] at h1 h2
    rw [h1.2.1, h1.2.2] at h2; exact Bool.noConfusion h2.2
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [B, C, Finset.mem_filter] at h1 h2
    rw [h1.2.1, h1.2.2] at h2; exact Bool.noConfusion h2.2
  have hunion : A ∪ B ∪ C = Finset.range M := by
    ext k; simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hk
      cases h1 : col k <;> cases h2 : col (k + 1)
      · exact Or.inr ⟨hk, rfl⟩
      · exact Or.inl (Or.inr ⟨hk, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨hk, rfl, rfl⟩)
      · exact Or.inr ⟨hk, rfl⟩
  have hcard_sum : A.card + B.card + C.card = M := by
    have h1 : (A ∪ B ∪ C).card = M := by rw [hunion, Finset.card_range]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB] at h1
    exact h1
  have hsum_split : ∑ k ∈ Finset.range M, w k =
      (∑ k ∈ A, w k) + (∑ k ∈ B, w k) + (∑ k ∈ C, w k) := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.sum_union hAB]
  have hC_ge : 2 * (C.card : ℝ) ≤ ∑ k ∈ C, w k := by
    calc 2 * (C.card : ℝ) = ∑ _ ∈ C, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ k ∈ C, w k := Finset.sum_le_sum (fun k hk => hsame k (Finset.mem_filter.mp hk).2)
  have hAB_ge : 2 * (A.card : ℝ) ≤ (∑ k ∈ A, w k) + (∑ k ∈ B, w k) := by
    have heq_fintype : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by
      simp [hbal]
    obtain ⟨e⟩ := Fintype.card_eq.mp heq_fintype
    have hB_rw : ∑ k ∈ B, w k = ∑ k : {x // x ∈ A}, w (e k).1 := by
      rw [← Finset.sum_coe_sort B w]
      exact (Equiv.sum_comp e (fun y : {x // x ∈ B} => w y.1)).symm
    have hA_rw : ∑ k ∈ A, w k = ∑ k : {x // x ∈ A}, w k.1 := (Finset.sum_coe_sort A w).symm
    rw [hA_rw, hB_rw, ← Finset.sum_add_distrib]
    calc 2 * (A.card : ℝ) = ∑ _ : {x // x ∈ A}, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ k : {x // x ∈ A}, (w k.1 + w (e k).1) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have hkA := (Finset.mem_filter.mp k.2).2
          have hkB := (Finset.mem_filter.mp (e k).2).2
          exact hpair k.1 (e k).1 hkA.1 hkA.2 hkB.1 hkB.2
  have hM_eq : (M : ℝ) = (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard_sum.symm
  have hAB_eq : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hbal
  linarith

/-- Contradiction from bounded birkhoff orbit θ* under H1 and H2. -/
lemma bounded_birkhoff_absurd {a b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b < 1)
    (hper : ∀ x ∈ Ico (0 : ℝ) 1, ∀ n : ℕ, 0 < n → IsPeriodicPt (cMap a b) n x →
      AvoidBP a b x ∧ 1 < sProd a b n x)
    (hdiv : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ico (0 : ℝ) 1,
      0 < n → minimalPeriod (cMap a b) x = n → R ≤ sProd a b n x)
    (hβα : semiH a b (1 / 2) < semiH a b 0 + 1)
    (θ K : ℝ) (hbdd : ∀ k : ℕ, birkhoff b (semiH a b 0) (semiH a b (1 / 2)) k θ ≤ K) :
    False := by
  classical
  set α := semiH a b 0
  set β := semiH a b (1 / 2)
  have hαβ : α < β := by linarith [semiH_zero_lt_half a hb1 hb2]
  set L := Real.log (2 * (1 + b)) - Real.log (2 * (1 - b))
  have hL_pos : 0 < L := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  set R := 4 * L + 2
  obtain ⟨N0, hN0⟩ := hdiv (Real.exp R)
  set N := max N0 3
  have hN3 : 3 ≤ N := le_max_right N0 3
  have hR : ∀ n ≥ N, ∀ x ∈ Ico (0 : ℝ) 1, 0 < n → minimalPeriod (cMap a b) x = n →
      Real.exp R ≤ sProd a b n x :=
    fun n hn => hN0 n (le_trans (le_max_left N0 3) hn)
  have hnotp := semiH_breakpoints_not_periodic hb1 hb2 hper
  obtain ⟨ηα, hηα_pos, hηα_lb, hηα_av⟩ :=
    exists_eta_avoiding_short_periods N α (fun d hd _ m => hnotp.1 d hd m)
  obtain ⟨ηβ, hηβ_pos, hηβ_lb, hηβ_av⟩ :=
    exists_eta_avoiding_short_periods N β (fun d hd _ m => hnotp.2 d hd m)
  have hcdαβ : 0 < cdist α β := by
    refine lt_of_le_of_ne (cdist_nonneg α β) (fun h0 => ?_)
    obtain ⟨m, hm⟩ := (cdist_eq_zero_iff α β).mp h0.symm
    have h1 : (m : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < (m : ℝ) := by linarith
    have hm1 : m < 0 := by exact_mod_cast h1
    have hm2 : -1 < m := by exact_mod_cast h2
    omega
  set ε := min (min (ηα / 4) (ηβ / 4)) (cdist α β / 5)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hε_α : 4 * ε ≤ ηα := by
    have h1 : ε ≤ min (ηα / 4) (ηβ / 4) := min_le_left _ _
    have h2 : min (ηα / 4) (ηβ / 4) ≤ ηα / 4 := min_le_left _ _
    linarith
  have hε_β : 4 * ε ≤ ηβ := by
    have h1 : ε ≤ min (ηα / 4) (ηβ / 4) := min_le_left _ _
    have h2 : min (ηα / 4) (ηβ / 4) ≤ ηβ / 4 := min_le_right _ _
    linarith
  have hε_sep : 5 * ε ≤ cdist α β := by
    have := min_le_right (min (ηα / 4) (ηβ / 4)) (cdist α β / 5); linarith
  let Hit : ℕ → Prop := fun n =>
    cdist ((2 : ℝ) ^ n * θ) α ≤ ε ∨ cdist ((2 : ℝ) ^ n * θ) β ≤ ε
  by_cases hinf_hit : ∀ M : ℕ, ∃ n ≥ M, Hit n
  · -- SUBCASE I: infinitely many hits to B(α, ε) ∪ B(β, ε)
    let h : ℕ → ℕ := Nat.rec (Nat.find (hinf_hit 0))
      (fun _ prev => Nat.find (hinf_hit (prev + 1)))
    have hh_hit : ∀ k : ℕ, Hit (h k) := by
      intro k; cases k with
      | zero => exact (Nat.find_spec (hinf_hit 0)).2
      | succ k => exact (Nat.find_spec (hinf_hit (h k + 1))).2
    have hh_strict : ∀ k : ℕ, h k < h (k + 1) := by
      intro k
      have := (Nat.find_spec (hinf_hit (h k + 1))).1
      change h k < Nat.find (hinf_hit (h k + 1))
      omega
    have hh_gap : ∀ k j : ℕ, h k < j → j < h (k + 1) → ¬ Hit j := by
      intro k j h1 h2 hhit
      have hmin := Nat.find_min (hinf_hit (h k + 1)) h2
      exact hmin ⟨by omega, hhit⟩
    let col : ℕ → Bool := fun k => decide (cdist ((2 : ℝ) ^ (h k) * θ) α ≤ ε)
    have hcol_t : ∀ k, col k = true → cdist ((2 : ℝ) ^ (h k) * θ) α ≤ ε := by
      intro k hk; simpa [col] using hk
    have hcol_f : ∀ k, col k = false → cdist ((2 : ℝ) ^ (h k) * θ) β ≤ ε := by
      intro k hk
      have hna : ¬ cdist ((2 : ℝ) ^ (h k) * θ) α ≤ ε := by simpa [col] using hk
      rcases hh_hit k with ha | hb
      · exact (hna ha).elim
      · exact hb
    let w : ℕ → ℝ := fun k => birkhoff b α β (h (k + 1) - h k) ((2 : ℝ) ^ (h k) * θ)
    have hw_tel : ∀ k, w k = birkhoff b α β (h (k + 1)) θ - birkhoff b α β (h k) θ := by
      intro k
      have hadd := birkhoff_add b α β (h k) (h (k + 1) - h k) θ
      rw [Nat.add_sub_of_le (le_of_lt (hh_strict k))] at hadd
      linarith
    have hsame : ∀ k, col k = col (k + 1) → (2 : ℝ) ≤ w k := by
      intro k heqc
      set q := h (k + 1) - h k
      set x := (2 : ℝ) ^ (h k) * θ
      have hqx : (2 : ℝ) ^ q * x = (2 : ℝ) ^ (h (k + 1)) * θ := by
        simp only [x, ← mul_assoc, ← pow_add]
        congr 2; have := hh_strict k; omega
      have hint : ∀ j : ℕ, 1 ≤ j → j + 1 < q →
          ε < cdist ((2 : ℝ) ^ j * x) α ∧ ε < cdist ((2 : ℝ) ^ j * x) β := by
        intro j hj1 hj2
        have hpowj : (2 : ℝ) ^ j * x = (2 : ℝ) ^ (h k + j) * θ := by
          simp only [x, ← mul_assoc, ← pow_add, add_comm j (h k)]
        rw [hpowj]
        have hnh := hh_gap k (h k + j) (by omega) (by omega)
        simp only [Hit, not_or, not_le] at hnh
        exact hnh
      have hclose_c : ∀ (c ηc : ℝ),
          cdist x c ≤ ε → cdist ((2 : ℝ) ^ q * x) c ≤ ε →
          4 * ε ≤ ηc →
          (∀ d : ℕ, 0 < d → d < N → ((2 : ℝ) ^ d + 1) * ηc ≤ cdist ((2 : ℝ) ^ d * c) c) →
          (∀ p : ℝ, cdist p c < ηc → ∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * p ≠ p + m) →
          (2 : ℝ) ≤ w k := by
        intro c ηc hxc hqxc h4ε hlb_c hav_c
        have hq2 : 2 ≤ q := by
          by_contra hlt2
          have hq1 : q = 1 := by have := hh_strict k; omega
          rw [hq1, pow_one] at hqxc
          have h1 := cdist_triangle (2 * c) (2 * x) c
          have h2 := cdist_double_le c x
          rw [cdist_comm c x] at h2
          have h3 := hlb_c 1 (by norm_num) (by omega)
          rw [pow_one] at h3
          linarith
        have hret : cdist ((2 : ℝ) ^ q * x) x ≤ 2 * ε := by
          have := cdist_triangle ((2 : ℝ) ^ q * x) c x
          rw [cdist_comm c x] at this
          linarith
        obtain ⟨p, m, hpm, hpx, hble⟩ := close_one_block hb1 hb2 hq2 hε_pos hret hint
        have hpc : cdist p c < ηc := by
          have := cdist_triangle p x c
          linarith
        have hRle := periodic_birkhoff_ge_R hb1 hb2 hper hR (by omega) hpm (hav_c p hpc)
        linarith
      cases hc : col k with
      | true =>
        have hc1 : col (k + 1) = true := heqc.symm.trans hc
        exact hclose_c α ηα (hcol_t k hc) (by rw [hqx]; exact hcol_t (k + 1) hc1) hε_α hηα_lb hηα_av
      | false =>
        have hc1 : col (k + 1) = false := heqc.symm.trans hc
        exact hclose_c β ηβ (hcol_f k hc) (by rw [hqx]; exact hcol_f (k + 1) hc1) hε_β hηβ_lb hηβ_av
    have hpair : ∀ k j, col k = true → col (k + 1) = false →
        col j = false → col (j + 1) = true → (2 : ℝ) ≤ w k + w j := by
      intro k j hk1 hk2 hj1 hj2
      set q1 := h (k + 1) - h k
      set q2 := h (j + 1) - h j
      have hq1 : 1 ≤ q1 := by have := hh_strict k; omega
      have hq2 : 1 ≤ q2 := by have := hh_strict j; omega
      set x1 := (2 : ℝ) ^ (h k) * θ
      set x2 := (2 : ℝ) ^ (h j) * θ
      have hqx1 : (2 : ℝ) ^ q1 * x1 = (2 : ℝ) ^ (h (k + 1)) * θ := by
        simp only [x1, ← mul_assoc, ← pow_add]
        congr 2; have := hh_strict k; omega
      have hqx2 : (2 : ℝ) ^ q2 * x2 = (2 : ℝ) ^ (h (j + 1)) * θ := by
        simp only [x2, ← mul_assoc, ← pow_add]
        congr 2; have := hh_strict j; omega
      have hx1α : cdist x1 α ≤ ε := hcol_t k hk1
      have hqx1β : cdist ((2 : ℝ) ^ q1 * x1) β ≤ ε := by rw [hqx1]; exact hcol_f (k + 1) hk2
      have hx2β : cdist x2 β ≤ ε := hcol_f j hj1
      have hqx2α : cdist ((2 : ℝ) ^ q2 * x2) α ≤ ε := by rw [hqx2]; exact hcol_t (j + 1) hj2
      have hq12 : 3 ≤ q1 + q2 := by
        by_contra hlt3
        have h11 : q1 = 1 ∧ q2 = 1 := by omega
        rw [h11.1, pow_one] at hqx1β
        rw [h11.2, pow_one] at hqx2α
        have h2αβ : cdist (2 * α) β ≤ 3 * ε := by
          have ht := cdist_triangle (2 * α) (2 * x1) β
          have hd := cdist_double_le α x1
          rw [cdist_comm α x1] at hd
          linarith
        have h2βα : cdist (2 * β) α ≤ 3 * ε := by
          have ht := cdist_triangle (2 * β) (2 * x2) α
          have hd := cdist_double_le β x2
          rw [cdist_comm β x2] at hd
          linarith
        have h4α : cdist ((2 : ℝ) ^ 2 * α) α ≤ 9 * ε := by
          have ht := cdist_triangle ((2 : ℝ) ^ 2 * α) (2 * β) α
          have hd : cdist ((2 : ℝ) ^ 2 * α) (2 * β) ≤ 2 * cdist (2 * α) β := by
            rw [show (2 : ℝ) ^ 2 * α = 2 * (2 * α) by ring]
            exact cdist_double_le (2 * α) β
          linarith
        have hlb2 := hηα_lb 2 (by norm_num) (by omega)
        norm_num at hlb2 h4α
        linarith
      have hret1 : cdist ((2 : ℝ) ^ q1 * x1) x2 ≤ 2 * ε := by
        have := cdist_triangle ((2 : ℝ) ^ q1 * x1) β x2
        rw [cdist_comm β x2] at this; linarith
      have hret2 : cdist ((2 : ℝ) ^ q2 * x2) x1 ≤ 2 * ε := by
        have := cdist_triangle ((2 : ℝ) ^ q2 * x2) α x1
        rw [cdist_comm α x1] at this; linarith
      have hint1 : ∀ i : ℕ, 1 ≤ i → i + 1 < q1 →
          ε < cdist ((2 : ℝ) ^ i * x1) α ∧ ε < cdist ((2 : ℝ) ^ i * x1) β := by
        intro i hi1 hi2
        have hpi : (2 : ℝ) ^ i * x1 = (2 : ℝ) ^ (h k + i) * θ := by
          simp only [x1, ← mul_assoc, ← pow_add, add_comm i (h k)]
        rw [hpi]
        have hnh := hh_gap k (h k + i) (by omega) (by omega)
        simp only [Hit, not_or, not_le] at hnh; exact hnh
      have hint2 : ∀ i : ℕ, 1 ≤ i → i + 1 < q2 →
          ε < cdist ((2 : ℝ) ^ i * x2) α ∧ ε < cdist ((2 : ℝ) ^ i * x2) β := by
        intro i hi1 hi2
        have hpi : (2 : ℝ) ^ i * x2 = (2 : ℝ) ^ (h j + i) * θ := by
          simp only [x2, ← mul_assoc, ← pow_add, add_comm i (h j)]
        rw [hpi]
        have hnh := hh_gap j (h j + i) (by omega) (by omega)
        simp only [Hit, not_or, not_le] at hnh; exact hnh
      obtain ⟨p1, Km, hpm, hp1x1, hble⟩ :=
        close_two_blocks hb1 hb2 hq1 hq2 hq12 hε_pos hret1 hret2 hint1 hint2
      have hp1α : cdist p1 α < ηα := by
        have := cdist_triangle p1 x1 α; linarith
      have hRle := periodic_birkhoff_ge_R hb1 hb2 hper hR (by omega) hpm (hηα_av p1 hp1α)
      linarith
    -- Pick a color occurring infinitely often
    have hinf_col : ∃ b0 : Bool, ∀ M : ℕ, ∃ k ≥ M, col k = b0 := by
      by_cases ht : ∀ M : ℕ, ∃ k ≥ M, col k = true
      · exact ⟨true, ht⟩
      · push Not at ht
        obtain ⟨M0, hM0⟩ := ht
        refine ⟨false, fun M => ⟨max M M0, le_max_left M M0, ?_⟩⟩
        have hnt := hM0 (max M M0) (le_max_right M M0)
        cases hc : col (max M M0)
        · rfl
        · exact (hnt hc).elim
    obtain ⟨b0, hb0⟩ := hinf_col
    obtain ⟨k0, _, hk0⟩ := hb0 0
    set M := ⌈max (K - birkhoff b α β (h k0) θ) 0⌉₊ + 1
    obtain ⟨k1, hk1_ge, hk1⟩ := hb0 (k0 + M)
    set len := k1 - k0
    have hlen_ge : M ≤ len := by omega
    have hwalk := two_state_walk_sum_ge (fun i => col (k0 + i)) (fun i => w (k0 + i))
      (fun i hi => hsame (k0 + i) (by simpa [Nat.add_assoc] using hi))
      (fun i j hi1 hi2 hj1 hj2 =>
        hpair (k0 + i) (k0 + j) hi1 (by simpa [Nat.add_assoc] using hi2)
          hj1 (by simpa [Nat.add_assoc] using hj2))
      len (by rw [show k0 + len = k1 by omega, add_zero, hk1, hk0])
    have htel : ∑ i ∈ Finset.range len, w (k0 + i) =
        birkhoff b α β (h k1) θ - birkhoff b α β (h k0) θ := by
      have hcongr : ∀ i ∈ Finset.range len,
          w (k0 + i) = birkhoff b α β (h (k0 + (i + 1))) θ - birkhoff b α β (h (k0 + i)) θ := by
        intro i _; rw [hw_tel (k0 + i), Nat.add_assoc]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub (fun i => birkhoff b α β (h (k0 + i)) θ) len]
      simp [show k0 + len = k1 by omega]
    have hM_gt : K - birkhoff b α β (h k0) θ < (len : ℝ) := by
      have h1 : (M : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr hlen_ge
      have h2 : max (K - birkhoff b α β (h k0) θ) 0 ≤ (⌈max (K - birkhoff b α β (h k0) θ) 0⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h3 : (M : ℝ) = (⌈max (K - birkhoff b α β (h k0) θ) 0⌉₊ : ℝ) + 1 := by simp [M]
      linarith [le_max_left (K - birkhoff b α β (h k0) θ) 0]
    have hK_le := hbdd (h k1)
    linarith
  · -- SUBCASE II: only finitely many hits to B(α, ε) ∪ B(β, ε)
    push Not at hinf_hit
    obtain ⟨M0, hM0⟩ := hinf_hit
    set θ' := (2 : ℝ) ^ M0 * θ
    set K' := K - birkhoff b α β M0 θ
    have hbdd' : ∀ n : ℕ, birkhoff b α β n θ' ≤ K' := by
      intro n
      have hadd := birkhoff_add b α β M0 n θ
      have h1 := hbdd (M0 + n)
      linarith
    have havoid' : ∀ n : ℕ, ε < cdist ((2 : ℝ) ^ n * θ') α ∧ ε < cdist ((2 : ℝ) ^ n * θ') β := by
      intro n
      have heq : (2 : ℝ) ^ n * θ' = (2 : ℝ) ^ (M0 + n) * θ := by
        simp only [θ', ← mul_assoc, ← pow_add, add_comm n M0]
      rw [heq]
      have hnh := hM0 (M0 + n) (Nat.le_add_right M0 n)
      simp only [Hit, not_or, not_le] at hnh
      exact hnh
    by_cases hIIa : ∃ z : ℝ,
        (∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * z ≠ z + m) ∧
        (∀ δ > 0, ∀ M : ℕ, ∃ n ≥ M, cdist ((2 : ℝ) ^ n * θ') z < δ)
    · -- Case IIa: accumulation point z outside short periodic orbits
      obtain ⟨z, hz_noshort, hz_acc⟩ := hIIa
      obtain ⟨ηz, hηz_pos, _, hηz_av⟩ := exists_eta_avoiding_short_periods N z hz_noshort
      set δ := min (ε / 2) (ηz / 3)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      let t : ℕ → ℕ := Nat.rec (Nat.find (hz_acc (δ / 2) (by linarith) 0))
        (fun _ prev => Nat.find (hz_acc (δ / 2) (by linarith) (prev + 1)))
      have ht_near : ∀ k : ℕ, cdist ((2 : ℝ) ^ (t k) * θ') z < δ / 2 := by
        intro k; cases k with
        | zero => exact (Nat.find_spec (hz_acc (δ / 2) (by linarith) 0)).2
        | succ k => exact (Nat.find_spec (hz_acc (δ / 2) (by linarith) (t k + 1))).2
      have ht_strict : ∀ k : ℕ, t k < t (k + 1) := by
        intro k
        have := (Nat.find_spec (hz_acc (δ / 2) (by linarith) (t k + 1))).1
        change t k < Nat.find (hz_acc (δ / 2) (by linarith) (t k + 1))
        omega
      have hstep_ge : ∀ k : ℕ, (2 : ℝ) ≤ birkhoff b α β (t (k + 1)) θ' - birkhoff b α β (t k) θ' := by
        intro k
        set q := t (k + 1) - t k
        have hq : 1 ≤ q := by have := ht_strict k; omega
        set x := (2 : ℝ) ^ (t k) * θ'
        have hqx : (2 : ℝ) ^ q * x = (2 : ℝ) ^ (t (k + 1)) * θ' := by
          simp only [x, ← mul_assoc, ← pow_add]
          congr 2; have := ht_strict k; omega
        have hret : cdist ((2 : ℝ) ^ q * x) x < δ := by
          have ht1 := cdist_triangle ((2 : ℝ) ^ q * x) z x
          rw [cdist_comm z x] at ht1
          have h1 := ht_near (k + 1); rw [← hqx] at h1
          have h2 := ht_near k
          linarith
        have hav : ∀ j : ℕ, j < q → δ ≤ cdist ((2 : ℝ) ^ j * x) α ∧ δ ≤ cdist ((2 : ℝ) ^ j * x) β := by
          intro j _
          have hpowj : (2 : ℝ) ^ j * x = (2 : ℝ) ^ (t k + j) * θ' := by
            simp only [x, ← mul_assoc, ← pow_add, add_comm j (t k)]
          rw [hpowj]
          have h1 := havoid' (t k + j)
          have hδε : δ ≤ ε / 2 := min_le_left _ _
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        obtain ⟨p, m, hpm, hpx, hbeq⟩ := close_one_block_zero_flips hq hδ_pos hret hav
        have hpz : cdist p z < ηz := by
          have ht1 := cdist_triangle p x z
          have h1 := ht_near k
          have hδη : δ ≤ ηz / 3 := min_le_right _ _
          linarith
        have hRle := periodic_birkhoff_ge_R hb1 hb2 hper hR (by omega) hpm (hηz_av p hpz)
        have hadd := birkhoff_add b α β (t k) q θ'
        rw [Nat.add_sub_of_le (le_of_lt (ht_strict k))] at hadd
        linarith
      have hgrow : ∀ m : ℕ, birkhoff b α β (t 0) θ' + 2 * (m : ℝ) ≤ birkhoff b α β (t m) θ' := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := hstep_ge m
          push_cast; linarith
      set m0 := ⌈max (K' - birkhoff b α β (t 0) θ') 0⌉₊ + 1
      have h1 := hgrow m0
      have h2 := hbdd' (t m0)
      have h3 : max (K' - birkhoff b α β (t 0) θ') 0 ≤ (⌈max (K' - birkhoff b α β (t 0) θ') 0⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h4 : (m0 : ℝ) = (⌈max (K' - birkhoff b α β (t 0) θ') 0⌉₊ : ℝ) + 1 := by simp [m0]
      linarith [le_max_left (K' - birkhoff b α β (t 0) θ') 0]
    · -- Case IIb: every accumulation point lies in the finite set Pshort of period < N points
      push Not at hIIa
      set Pshort : Finset ℝ :=
        (Finset.Ico 1 N).biUnion (fun d =>
          (Finset.range (2 ^ d - 1)).image (fun m : ℕ => (m : ℝ) / ((2 : ℝ) ^ d - 1)))
      have hPne : Pshort.Nonempty := by
        refine ⟨0, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), by norm_num⟩⟩⟩
      have hP_per : ∀ z ∈ Pshort, ∃ d : ℕ, 0 < d ∧ d < N ∧ ∃ m : ℤ, (2 : ℝ) ^ d * z = z + m := by
        intro z hz
        obtain ⟨d, hd, hm_mem⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hm_mem
        have hd1 : 0 < d := (Finset.mem_Ico.mp hd).1
        have hd2 : d < N := (Finset.mem_Ico.mp hd).2
        have hden : (2 : ℝ) ^ d - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
          linarith
        refine ⟨d, hd1, hd2, (m : ℤ), ?_⟩
        push_cast; field_simp; ring
      have hP_mem : ∀ z : ℝ, (∃ d : ℕ, 0 < d ∧ d < N ∧ ∃ m : ℤ, (2 : ℝ) ^ d * z = z + m) →
          Int.fract z ∈ Pshort := by
        rintro z ⟨d, hd1, hd2, m, hzm⟩
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
          linarith
        set zf := Int.fract z
        have hzf0 : 0 ≤ zf := Int.fract_nonneg z
        have hzf1 : zf < 1 := Int.fract_lt_one z
        set k : ℤ := m - ((2 : ℤ) ^ d - 1) * ⌊z⌋
        have hzf_eq : ((2 : ℝ) ^ d - 1) * zf = (k : ℝ) := by
          have hz_split : z = zf + (⌊z⌋ : ℝ) := (Int.fract_add_floor z).symm
          simp only [k]; push_cast
          linear_combination hzm - ((2 : ℝ) ^ d - 1) * hz_split
        have hk_nonneg : 0 ≤ k := by
          have : (0 : ℝ) ≤ (k : ℝ) := by rw [← hzf_eq]; exact mul_nonneg (le_of_lt hden_pos) hzf0
          exact_mod_cast this
        have hk_lt : k < (2 : ℤ) ^ d - 1 := by
          have : (k : ℝ) < (2 : ℝ) ^ d - 1 := by rw [← hzf_eq]; nlinarith
          exact_mod_cast this
        have hk_toNat_lt : k.toNat < 2 ^ d - 1 := by
          have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have : (k.toNat : ℤ) < ((2 ^ d - 1 : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg hk_nonneg, Nat.cast_sub h2d]; push_cast; exact hk_lt
          exact_mod_cast this
        refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Ico.mpr ⟨hd1, hd2⟩,
          Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr hk_toNat_lt, ?_⟩⟩
        have hkt : (k.toNat : ℝ) = (k : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_nonneg]
        rw [hkt, ← hzf_eq, mul_div_cancel_left₀ _ (ne_of_gt hden_pos)]
      -- For each z ∈ Pshort, choose its period d_z, positive birkhoff sum, and stability radius ρ_z
      have hP_local : ∀ z ∈ Pshort, ∃ d : ℕ, 0 < d ∧ ∃ ρ > 0,
          0 < birkhoff b α β d z ∧
          ∀ u : ℝ, cdist u z < ρ → birkhoff b α β d u = birkhoff b α β d z := by
        intro z hz
        obtain ⟨d, hd1, _, m, hzm⟩ := hP_per z hz
        have hpos_b := periodic_birkhoff_pos hb1 hb2 hper hd1 hzm
        have hne_rng : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd1⟩
        set g : ℕ → ℝ := fun j =>
          min (cdist ((2 : ℝ) ^ j * z) α) (cdist ((2 : ℝ) ^ j * z) β) / (2 : ℝ) ^ d
        set ρ := (Finset.range d).inf' hne_rng g
        have hρ_pos : 0 < ρ := by
          rw [Finset.lt_inf'_iff]
          intro j _
          have hper_j : (2 : ℝ) ^ d * ((2 : ℝ) ^ j * z) =
              (2 : ℝ) ^ j * z + (((2 : ℤ) ^ j * m : ℤ) : ℝ) := by
            push_cast
            calc (2 : ℝ) ^ d * ((2 : ℝ) ^ j * z) = (2 : ℝ) ^ j * ((2 : ℝ) ^ d * z) := by ring
              _ = (2 : ℝ) ^ j * (z + m) := by rw [hzm]
              _ = (2 : ℝ) ^ j * z + (2 : ℝ) ^ j * m := by ring
          have ha_pos : 0 < cdist ((2 : ℝ) ^ j * z) α := by
            refine lt_of_le_of_ne (cdist_nonneg _ _) (fun h0 => ?_)
            obtain ⟨r, hr⟩ := (cdist_eq_zero_iff _ _).mp h0.symm
            have hαp : (2 : ℝ) ^ d * α =
                α + (((2 : ℤ) ^ j * m - ((2 : ℤ) ^ d - 1) * r : ℤ) : ℝ) := by
              have hzj : (2 : ℝ) ^ j * z = α + (r : ℝ) := by linarith
              rw [hzj] at hper_j; push_cast at hper_j ⊢; linear_combination hper_j
            exact hnotp.1 d hd1 _ hαp
          have hb_pos : 0 < cdist ((2 : ℝ) ^ j * z) β := by
            refine lt_of_le_of_ne (cdist_nonneg _ _) (fun h0 => ?_)
            obtain ⟨r, hr⟩ := (cdist_eq_zero_iff _ _).mp h0.symm
            have hβp : (2 : ℝ) ^ d * β =
                β + (((2 : ℤ) ^ j * m - ((2 : ℤ) ^ d - 1) * r : ℤ) : ℝ) := by
              have hzj : (2 : ℝ) ^ j * z = β + (r : ℝ) := by linarith
              rw [hzj] at hper_j; push_cast at hper_j ⊢; linear_combination hper_j
            exact hnotp.2 d hd1 _ hβp
          exact div_pos (lt_min ha_pos hb_pos) (by positivity)
        refine ⟨d, hd1, ρ, hρ_pos, hpos_b, fun u hu => ?_⟩
        obtain ⟨k, hk⟩ := cdist_exists_int u z
        have heq_u : birkhoff b α β d u = birkhoff b α β d (u - k) := by
          have := birkhoff_add_int b α β d (u - k) k
          rw [sub_add_cancel] at this; exact this
        rw [heq_u]
        unfold birkhoff
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < d := Finset.mem_range.mp hj
        have hle_ρ : ρ ≤ g j := Finset.inf'_le g hj
        have hdist_j : |(2 : ℝ) ^ j * (u - k) - (2 : ℝ) ^ j * z| <
            min (cdist ((2 : ℝ) ^ j * z) α) (cdist ((2 : ℝ) ^ j * z) β) := by
          have heq1 : (2 : ℝ) ^ j * (u - k) - (2 : ℝ) ^ j * z = (2 : ℝ) ^ j * (u - z - k) := by ring
          rw [heq1, abs_mul, abs_of_pos (by positivity), hk]
          have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (le_of_lt hjlt)
          have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
          calc (2 : ℝ) ^ j * cdist u z
              ≤ (2 : ℝ) ^ d * cdist u z := mul_le_mul_of_nonneg_right hpow_le (cdist_nonneg _ _)
            _ < (2 : ℝ) ^ d * ρ := mul_lt_mul_of_pos_left hu h2d_pos
            _ ≤ (2 : ℝ) ^ d * g j := mul_le_mul_of_nonneg_left hle_ρ (le_of_lt h2d_pos)
            _ = min (cdist ((2 : ℝ) ^ j * z) α) (cdist ((2 : ℝ) ^ j * z) β) :=
                mul_div_cancel₀ _ (ne_of_gt h2d_pos)
        have hcongr := arc_congr_of_abs_sub_lt
          (lt_of_lt_of_le hdist_j (min_le_left _ _))
          (lt_of_lt_of_le hdist_j (min_le_right _ _))
        unfold phi; simp only [hcongr]
      -- Extract uniform ρ > 0 and c0 > 0 over Pshort
      have hP_unif : ∃ (d_of : ℝ → ℕ) (ρ c0 : ℝ), 0 < ρ ∧ 0 < c0 ∧
          ∀ z ∈ Pshort, 0 < d_of z ∧ c0 ≤ birkhoff b α β (d_of z) z ∧
            ∀ u : ℝ, cdist u z < ρ → birkhoff b α β (d_of z) u = birkhoff b α β (d_of z) z := by
        have hch : ∀ z : ℝ, ∃ d : ℕ, ∃ ρ > 0,
            (z ∈ Pshort → 0 < d ∧ 0 < birkhoff b α β d z ∧
              ∀ u : ℝ, cdist u z < ρ → birkhoff b α β d u = birkhoff b α β d z) := by
          intro z
          by_cases hz : z ∈ Pshort
          · obtain ⟨d, hd, ρ, hρ, hb, heq⟩ := hP_local z hz
            exact ⟨d, ρ, hρ, fun _ => ⟨hd, hb, heq⟩⟩
          · exact ⟨1, 1, zero_lt_one, fun h => (hz h).elim⟩
        choose d_of ρ_of hρ_of hspec using hch
        set ρ := Pshort.inf' hPne ρ_of
        set c0 := Pshort.inf' hPne (fun z => birkhoff b α β (d_of z) z)
        have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hPne).mpr (fun z _ => hρ_of z)
        have hc0_pos : 0 < c0 := (Finset.lt_inf'_iff hPne).mpr (fun z hz => (hspec z hz).2.1)
        refine ⟨d_of, ρ, c0, hρ_pos, hc0_pos, fun z hz => ?_⟩
        refine ⟨(hspec z hz).1, Finset.inf'_le (fun z => birkhoff b α β (d_of z) z) hz, fun u hu => ?_⟩
        exact (hspec z hz).2.2 u (lt_of_lt_of_le hu (Finset.inf'_le ρ_of hz))
      obtain ⟨d_of, ρ, c0, hρ_pos, hc0_pos, hPu⟩ := hP_unif
      have hclose_P : ∃ M1 : ℕ, ∀ n ≥ M1, ∃ z ∈ Pshort, cdist ((2 : ℝ) ^ n * θ') z < ρ := by
        by_contra hnot
        push Not at hnot
        let idx : ℕ → ℕ := Nat.rec (Nat.find (hnot 0))
          (fun _ prev => Nat.find (hnot (prev + 1)))
        have hidx_far : ∀ k : ℕ, ∀ z ∈ Pshort, ρ ≤ cdist ((2 : ℝ) ^ (idx k) * θ') z := by
          intro k; cases k with
          | zero => exact (Nat.find_spec (hnot 0)).2
          | succ k => exact (Nat.find_spec (hnot (idx k + 1))).2
        have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ (fun k => by
          have := (Nat.find_spec (hnot (idx k + 1))).1
          change idx k < Nat.find (hnot (idx k + 1))
          omega)
        set seq : ℕ → ℝ := fun k => Int.fract ((2 : ℝ) ^ (idx k) * θ')
        have hseq_mem : ∀ k, seq k ∈ Icc (0 : ℝ) 1 :=
          fun k => ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
        obtain ⟨zstar, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hseq_mem
        have hzstar_noshort : ∀ d : ℕ, 0 < d → d < N → ∀ m : ℤ, (2 : ℝ) ^ d * zstar ≠ zstar + m := by
          intro d hd1 hd2 m hzm
          have hz_in : Int.fract zstar ∈ Pshort := hP_mem zstar ⟨d, hd1, hd2, m, hzm⟩
          rw [Metric.tendsto_atTop] at hφ_tend
          obtain ⟨K0, hK0⟩ := hφ_tend (ρ / 2) (by linarith)
          have hd_lt : |seq (φ K0) - zstar| < ρ / 2 := by
            have := hK0 K0 le_rfl; rwa [Real.dist_eq] at this
          have hcd1 : cdist ((2 : ℝ) ^ (idx (φ K0)) * θ') (Int.fract zstar) < ρ / 2 := by
            have hfr1 : cdist ((2 : ℝ) ^ (idx (φ K0)) * θ') (Int.fract zstar) =
                cdist (seq (φ K0)) zstar := by
              have h1 := cdist_add_int_left (seq (φ K0)) zstar ⌊(2 : ℝ) ^ (idx (φ K0)) * θ'⌋
              rw [show seq (φ K0) + (⌊(2 : ℝ) ^ (idx (φ K0)) * θ'⌋ : ℝ) = (2 : ℝ) ^ (idx (φ K0)) * θ' by
                exact Int.fract_add_floor _] at h1
              have h2 := cdist_add_int_right ((2 : ℝ) ^ (idx (φ K0)) * θ') (Int.fract zstar) ⌊zstar⌋
              rw [Int.fract_add_floor] at h2
              linarith
            rw [hfr1]
            exact lt_of_le_of_lt (cdist_le_abs_sub _ _) hd_lt
          have hcd2 := hidx_far (φ K0) (Int.fract zstar) hz_in
          linarith
        obtain ⟨δ0, hδ0, M2, hM2⟩ := hIIa zstar hzstar_noshort
        rw [Metric.tendsto_atTop] at hφ_tend
        obtain ⟨K0, hK0⟩ := hφ_tend δ0 hδ0
        set K1 := max K0 M2
        have hidx_ge : M2 ≤ idx (φ K1) :=
          le_trans (le_max_right K0 M2) (le_trans (hφ_mono.id_le K1) (hidx_strict.id_le _))
        have hlt_dist : cdist ((2 : ℝ) ^ (idx (φ K1)) * θ') zstar < δ0 := by
          have h1 : |seq (φ K1) - zstar| < δ0 := by
            have := hK0 K1 (le_max_left K0 M2); rwa [Real.dist_eq] at this
          have h2 : cdist ((2 : ℝ) ^ (idx (φ K1)) * θ') zstar = cdist (seq (φ K1)) zstar := by
            have := cdist_add_int_left (seq (φ K1)) zstar ⌊(2 : ℝ) ^ (idx (φ K1)) * θ'⌋
            rw [Int.fract_add_floor] at this; exact this
          rw [h2]; exact lt_of_le_of_lt (cdist_le_abs_sub _ _) h1
        exact not_lt_of_ge (hM2 (idx (φ K1)) hidx_ge) hlt_dist
      obtain ⟨M1, hM1⟩ := hclose_P
      have hjump : ∀ n ≥ M1, ∃ d : ℕ, 0 < d ∧
          c0 ≤ birkhoff b α β (n + d) θ' - birkhoff b α β n θ' := by
        intro n hn
        obtain ⟨z, hzP, hcdz⟩ := hM1 n hn
        obtain ⟨hd_pos, hge_c0, hloc⟩ := hPu z hzP
        refine ⟨d_of z, hd_pos, ?_⟩
        have hadd := birkhoff_add b α β n (d_of z) θ'
        have heq := hloc ((2 : ℝ) ^ n * θ') hcdz
        linarith
      have hchain : ∀ k : ℕ, ∃ n ≥ M1, birkhoff b α β M1 θ' + (k : ℝ) * c0 ≤ birkhoff b α β n θ' := by
        intro k
        induction k with
        | zero => exact ⟨M1, le_rfl, by simp⟩
        | succ k ih =>
          obtain ⟨n, hn, hle⟩ := ih
          obtain ⟨d, _, hstep⟩ := hjump n hn
          refine ⟨n + d, by omega, ?_⟩
          push_cast; linarith
      set k0 := ⌈max ((K' - birkhoff b α β M1 θ') / c0) 0⌉₊ + 1
      obtain ⟨n0, _, hle0⟩ := hchain k0
      have hbdd0 := hbdd' n0
      have hk0_gt : (K' - birkhoff b α β M1 θ') / c0 < (k0 : ℝ) := by
        have h1 : max ((K' - birkhoff b α β M1 θ') / c0) 0 ≤
            (⌈max ((K' - birkhoff b α β M1 θ') / c0) 0⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (k0 : ℝ) = (⌈max ((K' - birkhoff b α β M1 θ') / c0) 0⌉₊ : ℝ) + 1 := by simp [k0]
        linarith [le_max_left ((K' - birkhoff b α β M1 θ') / c0) 0]
      have hmul := (div_lt_iff₀ hc0_pos).mp hk0_gt
      linarith

end MO508109

theorem OMA.solution : type_of% @OMA.S_mo_508109.main := by
  intro a b hb1 hb2 hper hdiv
  by_cases heq : MO508109.semiH a b (1 / 2) = MO508109.semiH a b 0 + 1
  · exact MO508109.expand_of_semiH_half_eq hb1 hb2 hper heq
  · have hαβ : MO508109.semiH a b 0 < MO508109.semiH a b (1 / 2) := by
      linarith [MO508109.semiH_zero_lt_half a hb1 hb2]
    have hβα : MO508109.semiH a b (1 / 2) < MO508109.semiH a b 0 + 1 :=
      lt_of_le_of_ne (MO508109.semiH_half_le_zero_add_one a hb1 hb2) heq
    by_cases hpos : ∃ n0 : ℕ, 0 < n0 ∧ ∀ θ : ℝ,
        0 < MO508109.birkhoff b (MO508109.semiH a b 0) (MO508109.semiH a b (1 / 2)) n0 θ
    · obtain ⟨n0, hn0, hpos_n0⟩ := hpos
      obtain ⟨δ, hδ, hinf⟩ :=
        MO508109.birkhoff_pos_implies_uniform b (MO508109.semiH a b 0) (MO508109.semiH a b (1 / 2)) n0 hpos_n0
      exact MO508109.expand_of_pos_birkhoff hb1 hb2 hn0 hδ hinf
    · exfalso
      push Not at hpos
      obtain ⟨θ, K, hbdd⟩ := MO508109.exists_bounded_birkhoff hb1 hb2 hαβ hβα hpos
      exact MO508109.bounded_birkhoff_absurd hb1 hb2 hper hdiv hβα θ K hbdd
