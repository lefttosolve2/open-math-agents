import OMAStatements.S_mo_186602

namespace Counter186602

open OMA.S_mo_186602 Complex MeasureTheory Filter Finset Set Metric
open scoped Topology Pointwise ENNReal NNReal

private abbrev A := ℕ → Fin 3
private noncomputable abbrev r : ℝ := 1/81
private noncomputable abbrev s : ℝ := 1/4
private noncomputable def digit (h : ℝ) (i : Fin 3) : ℂ :=
  (![0,(11/20:ℂ)+I*h,11/10] : Fin 3 → ℂ) i
private noncomputable def scale (k : ℕ) := r^k
private noncomputable def code (h : ℝ) (a : A) := ∑' k, scale k • digit h (a k)
private noncomputable def dust (h : ℝ) := range (code h)
private noncomputable def pre (h : ℝ) (a : A) (k : ℕ) := ∑ j ∈ Finset.range k, scale j • digit h (a j)
private def tail (a : A) (k : ℕ) : A := fun i => a (i+k)
private noncomputable def patch (h : ℝ) (a : A) (k : ℕ) : Set ℂ :=
  (fun z => pre h a k + scale k • z) '' dust h

private lemma sc_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity
private lemma sc_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ r) (by norm_num)

private lemma summ (h : ℝ) (a : A) : Summable fun k => scale k • digit h (a k) := by
  let M := ∑ i : Fin 3, ‖digit h i‖
  apply Summable.of_norm_bounded (g := fun k => r^k*M)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num)).mul_right M)
  intro k
  rw [norm_smul,Real.norm_of_nonneg (sc_pos _).le]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖digit h i‖) (fun _ _ => norm_nonneg _) (mem_univ _)) (sc_pos _).le

private lemma continuous_code (h : ℝ) : Continuous (code h) := by
  let M := ∑ i : Fin 3, ‖digit h i‖
  apply continuous_tsum (u := fun k => r^k*M)
  · intro k
    change Continuous (fun a : A => scale k • digit h (a k))
    exact ((continuous_of_discreteTopology (f := digit h)).comp (continuous_apply (A := fun _ : ℕ => Fin 3) k)).const_smul (scale k)
  · exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num)).mul_right M
  · intro k a
    rw [norm_smul,Real.norm_of_nonneg (sc_pos _).le]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖digit h i‖) (fun _ _ => norm_nonneg _) (mem_univ _)) (sc_pos _).le

private lemma compact_dust (h : ℝ) : IsCompact (dust h) := isCompact_range (continuous_code h)

private lemma split_code (h : ℝ) (a : A) (k : ℕ) :
    code h a = pre h a k + scale k • code h (tail a k) := by
  rw [code,← (summ h a).sum_add_tsum_nat_add k]
  unfold pre code
  rw [← (summ h (tail a k)).tsum_const_smul (scale k)]
  congr 1
  apply tsum_congr
  intro i
  simp [tail,scale,pow_add,mul_smul,mul_comm,add_comm]

private lemma pre_eq {a b : A} {k : ℕ} (he : ∀ i < k,a i=b i) (h : ℝ) :
    pre h a k = pre h b k := by
  apply sum_congr rfl
  intro i hi
  rw [he _ (mem_range.mp hi)]

private lemma dist_tail {a b : A} {k : ℕ} (he : ∀ i < k,a i=b i) (h : ℝ) :
    dist (code h a) (code h b) = scale k*dist (code h (tail a k)) (code h (tail b k)) := by
  rw [split_code h a k,split_code h b k,pre_eq he,dist_add_left,dist_smul₀,Real.norm_of_nonneg (sc_pos _).le]

private lemma patch_mem {a b : A} {k : ℕ} (he : ∀ i < k,a i=b i) (h : ℝ) :
    code h b ∈ patch h a k := ⟨_,⟨tail b k,rfl⟩,by dsimp only; rw [pre_eq he,← split_code]⟩

private lemma digit_dist {h : ℝ} (hh : h=1 ∨ h=1/100) (i j : Fin 3) :
    dist (digit h i) (digit h j) ≤ 7/6 := by
  rw [Complex.dist_eq,← sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (7/6:ℝ)), Complex.sq_norm]
  rcases hh with rfl|rfl <;> fin_cases i <;> fin_cases j <;> norm_num [digit,Complex.normSq_apply]

private lemma global_dist {h : ℝ} (hh : h=1 ∨ h=1/100) (a b : A) :
    dist (code h a) (code h b) ≤ 6/5 := by
  rw [dist_eq_norm,code,code,← (summ h a).tsum_sub (summ h b)]
  have hs := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num)).mul_right (7/6:ℝ)
  calc _ ≤ ∑' j, r^j*(7/6:ℝ) := by
             apply tsum_of_norm_bounded hs.hasSum
             intro j
             rw [← smul_sub,norm_smul,Real.norm_of_nonneg (sc_pos _).le]
             exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using digit_dist hh (a j) (b j)) (sc_pos _).le
       _ ≤ _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num)]; norm_num

private lemma head_distance {h : ℝ} (hh : h=1 ∨ h=1/100) (a b : A) :
    |dist (code h a) (code h b) - dist (digit h (a 0)) (digit h (b 0))| ≤ r*(6/5) := by
  rw [split_code h a 1,split_code h b 1]
  simp only [pre,Finset.range_one,Finset.sum_singleton,scale,pow_zero,one_smul,pow_one]
  rw [dist_eq_norm,dist_eq_norm,show digit h (a 0)+r • code h (tail a 1) -
     (digit h (b 0)+r • code h (tail b 1)) = digit h (a 0)-digit h (b 0)+
     r • (code h (tail a 1)-code h (tail b 1)) by rw [smul_sub]; abel]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ r)]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using global_dist hh (tail a 1) (tail b 1)) (by norm_num)

private lemma first {a b : A} (hne : a ≠ b) : ∃ k, (∀ i < k,a i=b i) ∧ a k≠b k := by
  classical
  have h : ∃ i,a i ≠ b i := Function.ne_iff.mp hne
  exact ⟨Nat.find h,fun i hi => not_not.mp (Nat.find_min h hi),Nat.find_spec h⟩

private lemma old_gap (a b : A) (he : a 0 ≠ b 0) : 1 ≤ dist (code 1 a) (code 1 b) := by
  have hh := (abs_le.mp (head_distance (Or.inl rfl) a b)).1
  have hd : 21/20 ≤ dist (digit 1 (a 0)) (digit 1 (b 0)) := by
    rw [Complex.dist_eq,← sq_le_sq₀ (by norm_num : 0 ≤ (21/20:ℝ)) (norm_nonneg _),Complex.sq_norm]
    generalize hi : a 0 = i at *
    generalize hj : b 0 = j at *
    fin_cases i <;> fin_cases j <;> norm_num [digit,Complex.normSq_apply] at *
  linarith

private lemma center_dist (a b : A) (he : a 0 = 1) :
    dist (code (1/100) b) (code (1/100) a) < 3/5 := by
  have hh := (abs_le.mp (head_distance (Or.inr rfl) b a)).2
  have hd : dist (digit (1/100) (b 0)) (digit (1/100) (a 0)) ≤ 14/25 := by
    rw [he,Complex.dist_eq,← sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (14/25:ℝ)),Complex.sq_norm]
    generalize b 0 = i
    fin_cases i <;> norm_num [digit,Complex.normSq_apply]
  linarith

private lemma ternary_head (a : A) :
    Real.ofDigits a = ((a 0).val + Real.ofDigits (tail a 1))/3 := by
  rw [Real.ofDigits_eq_sum_add_ofDigits a 1]
  unfold tail
  simp [Real.ofDigitsTerm]
  <;> ring

private lemma flat_head (a b : A) (he : a 0 ≠ b 0) :
    dist (Real.ofDigits a) (Real.ofDigits b)^4 ≤ dist (code (1/100) a) (code (1/100) b) := by
  let i := a 0
  let j := b 0
  have H := (abs_le.mp (head_distance (Or.inr rfl) a b)).1
  have hre := Complex.abs_re_le_norm (digit (1/100) i-digit (1/100) j)
  rw [← Complex.dist_eq] at hre
  have dig (z : Fin 3) : (digit (1/100) z).re = z.val*(11/20:ℝ) := by
    fin_cases z <;> norm_num [digit]
  rw [Complex.sub_re,dig,dig] at hre
  have p0 := Real.ofDigits_nonneg (tail a 1)
  have p1 := Real.ofDigits_le_one (tail a 1)
  have q0 := Real.ofDigits_nonneg (tail b 1)
  have q1 := Real.ofDigits_le_one (tail b 1)
  have upper : dist (Real.ofDigits a) (Real.ofDigits b) ≤ (|(i.val:ℝ)-j.val|+1)/3 := by
    rw [Real.dist_eq,ternary_head a,ternary_head b,abs_le]
    constructor <;> dsimp [i,j] <;> linarith [le_abs_self ((a 0).val-(b 0).val:ℝ),neg_abs_le ((a 0).val-(b 0).val:ℝ)]
  apply (pow_le_pow_left₀ dist_nonneg upper 4).trans
  change -(r*(6/5)) ≤ dist (code (1/100) a) (code (1/100) b)-dist (digit (1/100) i) (digit (1/100) j) at H
  change i ≠ j at he
  generalize hi : i = i' at H hre he ⊢
  generalize hj : j = j' at H hre he ⊢
  fin_cases i' <;> fin_cases j' <;> norm_num at * <;> linarith

private lemma quart (k : ℕ) : ((3:ℝ)^k)⁻¹^4 = scale k := by
  unfold scale
  rw [inv_pow,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num
  simp [one_div,inv_pow]

private lemma ternary_dist (a b : A) :
    dist (Real.ofDigits a) (Real.ofDigits b)^4 ≤ dist (code (1/100) a) (code (1/100) b) := by
  by_cases he : a=b
  · simp [he]
  obtain ⟨k,hk,hd⟩ := first he
  rw [dist_tail hk,Real.dist_eq,Real.ofDigits_eq_sum_add_ofDigits a k,Real.ofDigits_eq_sum_add_ofDigits b k]
  have eq : (∑ i ∈ Finset.range k, Real.ofDigitsTerm a i) = ∑ i ∈ Finset.range k, Real.ofDigitsTerm b i :=
    sum_congr rfl fun i hi => by rw [Real.ofDigitsTerm,Real.ofDigitsTerm,hk i (mem_range.mp hi)]
  norm_num only [Nat.cast_ofNat]
  rw [eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((3:ℝ)^k)⁻¹),
    mul_pow,quart]
  apply mul_le_mul_of_nonneg_left _ (sc_pos _).le
  exact flat_head (tail a k) (tail b k) (by simpa [tail] using hd)

private noncomputable def decoder (z : ℂ) := open Classical in if h : ∃ a, code (1/100) a = z then Real.ofDigits h.choose else 0

private lemma decode (a : A) : decoder (code (1/100) a) = Real.ofDigits a := by
  have hh : ∃ b,code (1/100) b=code (1/100) a := ⟨a,rfl⟩
  rw [decoder,dif_pos hh]
  have H := ternary_dist hh.choose a
  rw [hh.choose_spec,dist_self] at H
  by_contra hn
  exact (not_lt_of_ge H) (pow_pos (dist_pos.mpr hn) _)

private lemma lower_mass : 1 ≤ μH[s] (dust (1/100)) := by
  have hh : HolderOnWith 1 (1/4 : ℝ≥0) decoder (dust (1/100)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    simp only [decode,ENNReal.coe_one,one_mul,edist_dist,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : 0 ≤ s)]
    apply ENNReal.ofReal_le_ofReal
    rw [show s = (4:ℝ)⁻¹ by norm_num,Real.le_rpow_inv_iff_of_pos dist_nonneg dist_nonneg (by norm_num : (0:ℝ)<4)]
    simpa using ternary_dist a b
  have sub : Icc (0:ℝ) 1 ⊆ decoder '' dust (1/100) := by
    intro t ht
    obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn (b := 3) (by decide) ht
    exact ⟨_,⟨a,rfl⟩,(decode a).trans ha⟩
  have H := (measure_mono (μ := μH[1]) sub).trans (hh.hausdorffMeasure_image_le (by norm_num) zero_le_one)
  simpa [hausdorffMeasure_real,s] using H

private noncomputable def cost (x : ℝ) := ENNReal.ofReal (x^s)
private lemma cost_eq {x : ℝ} (hx : 0 ≤ x) : cost x = ENNReal.ofReal x ^ s :=
  (ENNReal.ofReal_rpow_of_nonneg hx (by norm_num : 0 ≤ s)).symm
private lemma cost_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cost (x*y) = cost x*cost y := by
  unfold cost
  rw [Real.mul_rpow hx hy,ENNReal.ofReal_mul (Real.rpow_nonneg hx _)]
private lemma cost_scale (k : ℕ) : cost (scale k) = ((3:ℝ≥0∞)^k)⁻¹ := by
  unfold cost
  rw [← quart,show s = (4:ℝ)⁻¹ by norm_num,show (((3:ℝ)^k)⁻¹^4) ^ (4:ℝ)⁻¹ = ((3:ℝ)^k)⁻¹ by exact_mod_cast Real.pow_rpow_inv_natCast (x := ((3:ℝ)^k)⁻¹) (by positivity) (by decide : (4:ℕ) ≠ 0)]
  simp

private lemma mass_copy (z : ℂ) (k : ℕ) (E : Set ℂ) :
    μH[s] ((fun x => z+scale k • x) '' E) = cost (scale k)*μH[s] E := by
  have iso : Isometry (fun x : ℂ => z+x) := Isometry.of_dist_eq (by intros; rw [dist_add_left])
  rw [show ((fun x => z+scale k • x) '' E) = (fun x : ℂ => z+x) '' (scale k • E) by
        rw [← Set.image_smul,Set.image_image],
      iso.hausdorffMeasure_image (Or.inl (by norm_num : 0 ≤ s)),
      Measure.hausdorffMeasure_smul₀ (by norm_num : 0 ≤ s) (sc_pos k).ne',cost_eq (sc_pos k).le]
  simp [ENNReal.smul_def,ENNReal.ofReal,Real.toNNReal_of_nonneg (sc_pos k).le,
    Real.nnnorm_of_nonneg (sc_pos k).le]
  rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]

private lemma mass_patch (h : ℝ) (a : A) (k : ℕ) : μH[s] (patch h a k) = cost (scale k)*μH[s] (dust h) :=
  mass_copy ..

private def extend {k : ℕ} (w : Fin k → Fin 3) : A := fun j => if hj : j<k then w ⟨j,hj⟩ else 0
private def word (a : A) (k : ℕ) (j : Fin k) := a j
private lemma same_word (a : A) (k : ℕ) (i : ℕ) (hi : i<k) : extend (word a k) i = a i := by simp [extend,word,hi]

private def paste (a u : A) (k : ℕ) : A := fun i => if i<k then a i else u (i-k)
private lemma paste_eq (h : ℝ) (a u : A) (k : ℕ) :
    code h (paste a u k) = pre h a k + scale k • code h u := by
  rw [split_code h (paste a u k) k,pre_eq (b := a) (by intro i hi; simp [paste,hi])]
  have H : tail (paste a u k) k = u := by funext i; simp [tail,paste]
  rw [H]

private lemma upper_mass (h : ℝ) (hh : h=1 ∨ h=1/100) : μH[s] (dust h) ≤ cost (6/5) := by
  let rad := fun k => ENNReal.ofReal (scale k*(6/5))
  let U := fun k (w : Fin k → Fin 3) => patch h (extend w) k
  have hr : Tendsto rad atTop (𝓝 0) := by
    simpa only [rad,Function.comp_def,zero_mul,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (sc_zero.mul_const (6/5:ℝ))
  have hd (k) (w : Fin k → Fin 3) : Metric.ediam (U k w) ≤ rad k := by
    apply ediam_le_of_forall_dist_le
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩ _ ⟨_,⟨b,rfl⟩,rfl⟩
    dsimp only
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg (sc_pos k).le]
    exact mul_le_mul_of_nonneg_left (global_dist hh a b) (sc_pos k).le
  have hc (k) : dust h ⊆ ⋃ w,U k w := by
    rintro _ ⟨a,rfl⟩
    exact mem_iUnion.mpr ⟨word a k,patch_mem (same_word a k) h⟩
  apply (Measure.hausdorffMeasure_le_liminf_sum s _ rad hr U (Eventually.of_forall hd) (Eventually.of_forall hc)).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently (Eventually.of_forall fun k => ?_)
  calc _ ≤ ∑ _ : Fin k → Fin 3, (rad k)^s := sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hd k w) (by norm_num)
       _ = cost (6/5) := by
         rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
         change (↑(3^k:ℕ):ℝ≥0∞)*ENNReal.ofReal (scale k*(6/5))^s = _
         rw [← cost_eq (mul_nonneg (sc_pos k).le (by norm_num) : 0 ≤ scale k*(6/5)),cost_mul (sc_pos k).le (by norm_num),cost_scale,← mul_assoc]
         push_cast
         rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

private lemma cost_mono {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : cost u ≤ cost v :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hu hv (by norm_num))

private lemma cost_pos {u : ℝ} (hu : 0 < u) : 0 < cost u :=
  ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu _)

private lemma upper_density (a : A) : density s (dust 1) (code 1 a) ≤ cost (3/5) := by
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  have hsmall : ∃ k, scale k ≤ R := (sc_zero.eventually (gt_mem_nhds hR)).exists.imp fun k hk => hk.le
  let k := Nat.find hsmall
  have H (i : ℕ) (hi : i<k) : R < scale i := lt_of_not_ge (Nat.find_min hsmall hi)
  have sub : dust 1 ∩ ball (code 1 a) R ⊆ patch 1 a k := by
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    apply patch_mem
    intro j hj
    by_contra hne
    have hne' : a ≠ b := fun eq => hne (congrFun eq j)
    obtain ⟨i,hi,hd⟩ := first hne'
    have hij : i ≤ j := by by_contra! hlt; exact hne (hi j hlt)
    have gap := old_gap (tail a i) (tail b i) (by simpa [tail] using hd)
    rw [mem_ball,dist_comm,dist_tail hi] at hb
    have := H i (lt_of_le_of_lt hij hj)
    nlinarith [sc_pos i]
  change μH[s] _ / cost (2*R) ≤ _
  apply (ENNReal.div_le_iff (cost_pos (by positivity)).ne' ENNReal.ofReal_ne_top).mpr
  apply (measure_mono sub).trans
  rw [mass_patch,← cost_mul (by norm_num) (by positivity)]
  calc _ ≤ cost R * cost (6/5) := mul_le_mul' (cost_mono (sc_pos _).le (Nat.find_spec hsmall)) (upper_mass 1 (Or.inl rfl))
       _ = _ := by rw [← cost_mul hR.le (by norm_num)]; congr 1; ring

private lemma lower_density (a : A) (good : ∃ᶠ k in atTop,a k = 1) :
    cost (5/6) ≤ density s (dust (1/100)) (code (1/100) a) := by
  let h : ℝ := 1/100
  let R := fun k => scale k*(3/5)
  have tend : Tendsto R atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using sc_zero.mul_const (3/5:ℝ),Eventually.of_forall fun k => ?_⟩
    change 0 < scale k*(3/5)
    positivity [sc_pos k]
  apply le_limsup_of_frequently_le'
  apply tend.frequently
  apply good.mono
  intro k hk
  have sub : patch h a k ⊆ dust h ∩ ball (code h a) (R k) := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    refine ⟨⟨paste a u k,paste_eq h a u k⟩,?_⟩
    rw [mem_ball,split_code h a k,dist_add_left,dist_smul₀,Real.norm_of_nonneg (sc_pos k).le]
    exact mul_lt_mul_of_pos_left (center_dist (tail a k) u (by simpa [tail] using hk)) (sc_pos k)
  change cost (5/6) ≤ μH[s] (dust h ∩ ball _ (R k))/cost (2*R k)
  have hR : 0 < 2*R k := by dsimp [R]; positivity [sc_pos k]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (cost_pos hR).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  calc _ = cost (scale k) := by rw [← cost_mul (by norm_num) hR.le]; dsimp [R]; congr 1; ring
       _ ≤ cost (scale k)*μH[s] (dust h) := le_mul_of_one_le_right' lower_mass
       _ ≤ _ := (mass_patch h a k ▸ measure_mono sub)

private noncomputable def avoid := code 1 '' {a : A | ∀ i,a i ≠ 1}

private lemma avoid_null : μH[s] avoid = 0 := by
  let B := fun i : Fin 3 => (fun z : ℂ => digit 1 i + scale 1 • z) '' avoid
  have sub : avoid ⊆ B 0 ∪ B 2 := by
    rintro _ ⟨a,ha,rfl⟩
    have ht : code 1 (tail a 1) ∈ avoid := ⟨_,fun j => ha _,rfl⟩
    have eq : code 1 a = digit 1 (a 0)+scale 1 • code 1 (tail a 1) := by
      nth_rw 1 [split_code 1 a 1]
      simp [pre,scale]
    have hm : a 0 ≠ 1 := ha 0
    have hd : a 0 = 0 ∨ a 0 = 2 := by omega
    rcases hd with hi|hi
    · exact Or.inl ⟨_,ht,by simpa [hi] using eq.symm⟩
    · exact Or.inr ⟨_,ht,by simpa [hi] using eq.symm⟩
  have hu : μH[s] avoid ≤ cost (6/5) :=
    (measure_mono (show avoid ⊆ dust 1 from image_subset_range ..)).trans (upper_mass _ (Or.inl rfl))
  have hf : μH[s] avoid ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have HH := (measure_mono (μ := μH[s]) sub).trans (measure_union_le _ _)
  dsimp only [B] at HH
  rw [mass_copy,mass_copy,cost_scale] at HH
  have F := ENNReal.toReal_mono (by finiteness) HH
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul] at F
  norm_num at F
  exact (ENNReal.toReal_eq_zero_iff _).mp (by linarith [ENNReal.toReal_nonneg (a := μH[s] avoid)]) |>.resolve_right hf

private noncomputable def bad : Set ℂ := ⋃ k : ℕ, ⋃ w : Fin k → Fin 3,
  (fun z : ℂ => pre 1 (extend w) k + scale k • z) '' avoid

private lemma bad_null : μH[s] bad = 0 := by
  apply measure_iUnion_null
  intro k
  apply measure_iUnion_null
  intro w
  rw [mass_copy,avoid_null,mul_zero]

private lemma good_of_not_bad (a : A) (h : code 1 a ∉ bad) : ∃ᶠ k in atTop, a k = 1 := by
  by_contra hn
  obtain ⟨k,hk⟩ := eventually_atTop.mp (not_frequently.mp hn)
  apply h
  apply mem_iUnion.mpr
  refine ⟨k,mem_iUnion.mpr ⟨word a k,code 1 (tail a k),⟨tail a k,fun i => hk (i+k) (by omega),rfl⟩,?_⟩⟩
  dsimp only
  rw [pre_eq (same_word a k),← split_code]

private noncomputable def flatten : ℂ →L[ℝ] ℂ :=
  ofRealCLM.comp reCLM + (I/100) • (ofRealCLM.comp imCLM)

private lemma flat_apply (z : ℂ) : flatten z = (z.re:ℂ)+(I/100)*z.im := rfl

private lemma flat_inj : Function.Injective flatten := by
  intro a b eq
  simp only [flat_apply] at eq
  apply Complex.ext
  · simpa using congrArg Complex.re eq
  · have H := congrArg Complex.im eq
    simp at H
    linarith

private lemma flat_code (a : A) : flatten (code 1 a) = code (1/100) a := by
  unfold code
  rw [flatten.map_tsum (summ 1 a)]
  apply tsum_congr
  intro k
  rw [map_smul]
  congr 1
  generalize a k = i
  fin_cases i <;> norm_num [digit,flat_apply] <;> ring

private lemma image_flat : flatten '' dust 1 = dust (1/100) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(flat_code a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,flat_code a⟩

private lemma pos_old : 0 < μH[s] (dust 1) := by
  by_contra! hh
  have H := flatten.lipschitz.hausdorffMeasure_image_le (by norm_num : 0 ≤ s) (dust 1)
  rw [image_flat,nonpos_iff_eq_zero.mp hh,mul_zero] at H
  exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞)<1)) (lower_mass.trans H)

private lemma violation (h : type_of% @OMA.S_mo_186602.main) : False := by
  have hm := (compact_dust 1).measurableSet
  have hj (x : ℂ) : LinearMap.det (fderiv ℝ flatten x).toLinearMap ≠ 0 := by
    rw [flatten.fderiv]
    exact fun he => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot_of_injective flat_inj)
  have he := h ℂ s (dust 1) flatten (by norm_num) hm.nullMeasurableSet pos_old
    (lt_of_le_of_lt (upper_mass 1 (Or.inl rfl)) ENNReal.ofReal_lt_top) flatten.contDiff hj
  have hb : ∀ᵐ z ∂μH[s], z ∉ bad := ae_iff.mpr (by simpa using bad_null)
  obtain ⟨z,⟨a,rfl⟩,he',hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos_old.ne' (he.and (ae_restrict_of_ae hb))
  rw [image_flat,flat_code] at he'
  have lo := lower_density a (good_of_not_bad a hg)
  have up := upper_density a
  rw [he'] at up
  have lt : cost (3/5) < cost (5/6) := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact lt.not_ge (lo.trans up)

end Counter186602

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186602.main) := by
  exact Counter186602.violation

