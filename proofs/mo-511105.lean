import OMAStatements.S_mo_511105

open Set Filter Topology
namespace OMA.S_mo_511105

abbrev P := ℂ × ℂ × ℂ
noncomputable def F (z : ℂ) := z + Complex.sin z
noncomputable def W (p : P) := F p.1
def S : Set P := {p | F p.2.1 = W p ∧ F p.2.2 = W p ∧ p.1 + p.2.1 + p.2.2 = 2 * W p}

lemma f_cont : Continuous F := continuous_id.add Complex.continuous_sin
lemma w_cont : Continuous W := f_cont.comp continuous_fst
lemma s_closed : IsClosed S :=
  (isClosed_eq (f_cont.comp continuous_snd.fst) w_cont).inter
    ((isClosed_eq (f_cont.comp continuous_snd.snd) w_cont).inter
      (isClosed_eq ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd)
        (continuous_const.mul w_cont)))

lemma regular {a b c w : ℂ} (ha : F a = w) (hb : F b = w) (hc : F c = w)
    (hs : a + b + c = 2 * w) : 1 + Complex.cos a ≠ 0 := by
  intro h
  have hca : Complex.cos a = -1 := by linear_combination h
  have hsa : Complex.sin a = 0 := by
    have hh := Complex.sin_sq_add_cos_sq a
    rw [hca] at hh
    have h' : Complex.sin a * Complex.sin a = 0 := by linear_combination hh
    exact (mul_eq_zero.mp h').elim id id
  simp only [F, hsa, add_zero] at ha
  rw [← ha] at hb hc hs
  have h₁ : c = a - b := by linear_combination hs
  have h₂ : Complex.sin b = c := by unfold F at hb; linear_combination hb - hs
  have h₃ : Complex.sin c = b := by unfold F at hc; linear_combination hc - hs
  have h₄ : Complex.sin c = Complex.sin b := by
    rw [h₁, Complex.sin_sub, hca, hsa]
    ring
  have he : c = b := h₂.symm.trans (h₄.symm.trans h₃)
  have hab : a = b + b := by rw [he] at hs; linear_combination -hs
  have hh := Complex.sin_sq_add_cos_sq b
  rw [hab, Complex.cos_add, ← pow_two, ← pow_two] at hca
  have hc0 : Complex.cos b * Complex.cos b = 0 := by linear_combination (hca + hh) / 2
  have hcos : Complex.cos b = 0 := (mul_eq_zero.mp hc0).elim id id
  have hb2 : b ^ 2 = 1 := by simpa [h₂.trans he, hcos] using hh
  have hmul : (b - 1) * (b + 1) = 0 := by linear_combination hb2
  have hp : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hn : Complex.cos 1 ≠ 0 := by
    intro heq
    have hr := congrArg Complex.re heq
    change (Complex.cos ((1 : ℝ) : ℂ)).re = (0 : ℂ).re at hr
    rw [Complex.cos_ofReal_re, Complex.zero_re] at hr
    exact hp.ne' hr
  rcases mul_eq_zero.mp hmul with hb' | hb'
  · exact hn ((sub_eq_zero.mp hb') ▸ hcos)
  · have hb' : b = -1 := by linear_combination hb'
    rw [hb', Complex.cos_neg] at hcos
    exact hn hcos

lemma inv_branch (a : ℂ) (ha : 1 + Complex.cos a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (F a) ∧ g (F a) = a ∧
      (∀ᶠ z in 𝓝 a, g (F z) = z) ∧ (∀ᶠ w in 𝓝 (F a), F (g w) = w) := by
  have hd : HasStrictDerivAt F (1 + Complex.cos a) a :=
    (hasStrictDerivAt_id a).add (Complex.hasStrictDerivAt_sin a)
  let h := hd.hasStrictFDerivAt_equiv ha
  let e := h.toOpenPartialHomeomorph F
  have hs : a ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have hf : AnalyticAt ℂ F a := (show AnalyticAt ℂ id a from analyticAt_id).add Complex.analyticAt_sin
  exact ⟨e.symm, e.analyticAt_symm' hs hf h.hasFDerivAt.fderiv, e.left_inv hs,
    h.eventually_left_inverse, h.eventually_right_inverse⟩

lemma sin_growth (z : ℂ) : 3 * |z.im| ≤ ‖Complex.sin z‖ + 10 := by
  have aux (u : ℂ) (hu : 0 ≤ u.im) : 3 * u.im ≤ ‖Complex.sin u‖ + 10 := by
    have e₁ : ‖Complex.exp (-u * Complex.I)‖ = Real.exp u.im := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have e₂ : ‖Complex.exp (u * Complex.I)‖ = Real.exp (-u.im) := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hd : ‖Complex.sin u‖ =
        ‖Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I)‖ / 2 := by
      simp [Complex.sin]
    have hn := norm_add_le (Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I))
      (Complex.exp (u * Complex.I))
    rw [sub_add_cancel, e₁, e₂] at hn
    have hsmall : Real.exp (-u.im) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hbig := Real.quadratic_le_exp_of_nonneg hu
    nlinarith [sq_nonneg (u.im - 4)]
  by_cases hz : 0 ≤ z.im
  · simpa [abs_of_nonneg hz] using aux z hz
  · simpa [abs_of_neg (lt_of_not_ge hz)] using aux (-z) (by simp; linarith)

lemma im_bound {z w : ℂ} (h : F z = w) :
    2 * |z.im| ≤ |w.re| + |w.im| + |z.re| + 10 := by
  have hh : Complex.sin z = w - z := by unfold F at h; linear_combination h
  have h₁ := sin_growth z
  have h₂ := norm_sub_le w z
  have h₃ := Complex.norm_le_abs_re_add_abs_im w
  have h₄ := Complex.norm_le_abs_re_add_abs_im z
  rw [hh] at h₁
  linarith

lemma boundary (z : ℂ) (h : Real.sin z.re = 0) : (F z).re = z.re := by
  simp [F, Complex.sin_eq z, ← Complex.ofReal_sin, h, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, Complex.mul_re, Complex.mul_im]

lemma derived_mem {p : P} (hp : p ∈ derivedSet S) : p ∈ S :=
  (isClosed_iff_derivedSet_subset S).mp s_closed hp

lemma accumulation_branch {p : P} (hp : p ∈ derivedSet S) :
    ∃ G : ℂ → P, ContinuousAt G (W p) ∧ G (W p) = p ∧
      ∀ᶠ w in 𝓝 (W p), G w ∈ derivedSet S ∧ W (G w) = w := by
  have hps := derived_mem hp
  obtain ⟨hb, hc, hs⟩ : F p.2.1 = W p ∧ F p.2.2 = W p ∧
      p.1 + p.2.1 + p.2.2 = 2 * W p := hps
  have ha : F p.1 = W p := rfl
  obtain ⟨g₁, a₁, e₁, l₁, r₁⟩ := inv_branch p.1 (regular ha hb hc hs)
  obtain ⟨g₂, a₂, e₂, l₂, r₂⟩ := inv_branch p.2.1 (regular hb ha hc (by linear_combination hs))
  obtain ⟨g₃, a₃, e₃, l₃, r₃⟩ := inv_branch p.2.2 (regular hc ha hb (by linear_combination hs))
  rw [ha] at a₁ e₁ r₁
  rw [hb] at a₂ e₂ r₂
  rw [hc] at a₃ e₃ r₃
  let G : ℂ → P := fun w => (g₁ w, g₂ w, g₃ w)
  have hGp : G (W p) = p := Prod.ext e₁ (Prod.ext e₂ e₃)
  let L := 𝓝[≠] p ⊓ 𝓟 S
  letI : L.NeBot := hp
  have hl : L ≤ 𝓝 p := inf_le_left.trans nhdsWithin_le_nhds
  have hLS : ∀ᶠ q in L, q ∈ S := mem_inf_of_right (by simp)
  have hLn : ∀ᶠ q in L, q ∈ ({p} : Set P)ᶜ := mem_inf_of_left self_mem_nhdsWithin
  have localEq : ∀ᶠ q in L, G (W q) = q := by
    have j₁ : Tendsto (fun q : P => q.1) L (𝓝 p.1) := continuous_fst.continuousAt.tendsto.mono_left hl
    have j₂ : Tendsto (fun q : P => q.2.1) L (𝓝 p.2.1) := continuous_snd.fst.continuousAt.tendsto.mono_left hl
    have j₃ : Tendsto (fun q : P => q.2.2) L (𝓝 p.2.2) := continuous_snd.snd.continuousAt.tendsto.mono_left hl
    filter_upwards [j₁.eventually l₁, j₂.eventually l₂, j₃.eventually l₃, hLS] with q k₁ k₂ k₃ hq
    obtain ⟨hq₂, hq₃, _⟩ := hq
    exact Prod.ext k₁ (Prod.ext (hq₂ ▸ k₂) (hq₃ ▸ k₃))
  have hWt : Tendsto W L (𝓝[≠] (W p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨w_cont.continuousAt.tendsto.mono_left hl, ?_⟩
    filter_upwards [localEq, hLn] with q hq hn
    intro heq
    have hh : W q = W p := mem_singleton_iff.mp heq
    exact hn (mem_singleton_iff.mpr (hq.symm.trans (hh ▸ hGp)))
  have hf : ∃ᶠ w in 𝓝[≠] (W p), g₁ w + g₂ w + g₃ w = 2 * w := by
    intro hn
    have hn' : ∀ᶠ q in L, ¬ (g₁ (W q) + g₂ (W q) + g₃ (W q) = 2 * W q) := hWt.eventually hn
    have bad : ∀ᶠ q in L, False := by
      filter_upwards [hn', localEq, hLS] with q hq he hm
      apply hq
      change (G (W q)).1 + (G (W q)).2.1 + (G (W q)).2.2 = 2 * W q
      rw [he]
      exact hm.2.2
    obtain ⟨_, hh⟩ := Filter.Eventually.exists bad
    exact hh
  have hsum := ((a₁.add a₂).add a₃).frequently_eq_iff_eventually_eq
    ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) (W p)).mul
      (analyticAt_id : AnalyticAt ℂ id (W p))) |>.mp hf
  have hgood : ∀ᶠ w in 𝓝 (W p), G w ∈ S ∧ W (G w) = w := by
    filter_upwards [r₁, r₂, r₃, hsum] with w hr₁ hr₂ hr₃ hsum'
    refine ⟨?_, hr₁⟩
    change F (g₂ w) = F (g₁ w) ∧ F (g₃ w) = F (g₁ w) ∧
      g₁ w + g₂ w + g₃ w = 2 * F (g₁ w)
    rw [hr₁, hr₂, hr₃]
    exact ⟨rfl, rfl, hsum'⟩
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.mp hgood
  refine ⟨G, a₁.continuousAt.prodMk (a₂.continuousAt.prodMk a₃.continuousAt), hGp, ?_⟩
  filter_upwards [hUo.mem_nhds hpU, a₁.eventually_analyticAt,
    a₂.eventually_analyticAt, a₃.eventually_analyticAt] with w hw b₁ b₂ b₃
  refine ⟨?_, (hU hw).2⟩
  have hGt : Tendsto G (𝓝[≠] w) (𝓝[≠] (G w) ⊓ 𝓟 S) := by
    have hu : ∀ᶠ v in 𝓝 w, v ∈ U := hUo.mem_nhds hw
    have hGU := hu.filter_mono (show 𝓝[≠] w ≤ 𝓝 w from nhdsWithin_le_nhds)
    refine tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, tendsto_principal.mpr ?_⟩
    · exact (b₁.continuousAt.prodMk (b₂.continuousAt.prodMk b₃.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hGU, (self_mem_nhdsWithin : ({w} : Set ℂ)ᶜ ∈ 𝓝[≠] w)] with v hv hne
      intro he
      apply hne
      exact mem_singleton_iff.mpr ((hU hv).2.symm.trans ((congrArg W (mem_singleton_iff.mp he)).trans (hU hw).2))
    · exact hGU.mono fun _ hv => (hU hv).1
  exact hGt.neBot

lemma box_bound {p : P} {M : ℝ} (hp : p ∈ S)
    (ha : |p.1.re| ≤ M) (hb : |p.2.1.re| ≤ M) (hc : |p.2.2.re| ≤ M) :
    |(W p).im| ≤ 3 * (|(W p).re| + M + 10) ∧
      ‖p‖ ≤ M + 2 * (|(W p).re| + M + 10) := by
  have h₁ := im_bound (show F p.1 = W p from rfl)
  have h₂ := im_bound hp.1
  have h₃ := im_bound hp.2.1
  have hi : p.1.im + p.2.1.im + p.2.2.im = 2 * (W p).im := by
    simpa [Complex.mul_im] using congrArg Complex.im hp.2.2
  have h₄ := (abs_add_le (p.1.im + p.2.1.im) p.2.2.im).trans
    (add_le_add_left (abs_add_le p.1.im p.2.1.im) _)
  rw [hi, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₄
  have hw : |(W p).im| ≤ 3 * (|(W p).re| + M + 10) := by linarith
  refine ⟨hw, ?_⟩
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  exact ⟨by linarith [Complex.norm_le_abs_re_add_abs_im p.1],
    by linarith [Complex.norm_le_abs_re_add_abs_im p.2.1],
    by linarith [Complex.norm_le_abs_re_add_abs_im p.2.2]⟩

lemma inside_wall {z w : ℂ} {M : ℝ} (hsin : Real.sin M = 0)
    (hw : |w.re| < M) (h : F z = w) (hz : |z.re| ≤ M) : |z.re| < M := by
  refine lt_of_le_of_ne hz ?_
  intro he
  have hh : Real.sin z.re = 0 := by
    rcases abs_choice z.re with h₁ | h₂
    · rwa [h₁.symm.trans he]
    · have hr : z.re = -M := by linarith [h₂.symm.trans he]
      rw [hr, Real.sin_neg, hsin, neg_zero]
  have h' := boundary z hh
  rw [h] at h'
  exact hw.ne (by rw [h', he])

lemma no_acc (p : P) : p ∉ derivedSet S := by
  intro hp
  let t := (W p).re
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| + |p.1.re| + |p.2.1.re| + |p.2.2.re|)
  let M : ℝ := n * Real.pi
  have hnM : (n : ℝ) ≤ M := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg n)
  have ht : |t| < M := by linarith [abs_nonneg p.1.re, abs_nonneg p.2.1.re, abs_nonneg p.2.2.re]
  let C : Set P := {q | q ∈ derivedSet S ∧ (W q).re = t ∧
    |q.1.re| ≤ M ∧ |q.2.1.re| ≤ M ∧ |q.2.2.re| ≤ M}
  have hC : IsClosed C := by
    exact (isClosed_derivedSet S).inter ((isClosed_eq (Complex.continuous_re.comp w_cont) continuous_const).inter
      ((isClosed_le (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
        ((isClosed_le (Complex.continuous_re.comp continuous_snd.fst).abs continuous_const).inter
          (isClosed_le (Complex.continuous_re.comp continuous_snd.snd).abs continuous_const))))
  let K := |t| + M + 10
  have hComp : IsCompact C := (isCompact_closedBall (0 : P) (M + 2 * K)).of_isClosed_subset hC (by
    intro q hq
    obtain ⟨hqD, hqR, hqa, hqb, hqc⟩ := hq
    have h := (box_bound (derived_mem hqD) hqa hqb hqc).2
    rw [hqR] at h
    simpa [Metric.mem_closedBall, dist_eq_norm, K] using h)
  let I : Set ℝ := (fun q : P => (W q).im) '' C
  have hIclosed : IsClosed I := (hComp.image (Complex.continuous_im.comp w_cont)).isClosed
  have hIopen : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q, hq, rfl⟩
    obtain ⟨hqD, hqR, hqa, hqb, hqc⟩ := hq
    have hqs := derived_mem hqD
    have htq : |(W q).re| < M := by rwa [hqR]
    have hsin : Real.sin M = 0 := Real.sin_nat_mul_pi n
    have hqa' := inside_wall hsin htq (show F q.1 = W q from rfl) hqa
    have hqb' := inside_wall hsin htq hqs.1 hqb
    have hqc' := inside_wall hsin htq hqs.2.1 hqc
    obtain ⟨G, hG, hGe, hGa⟩ := accumulation_branch hqD
    have hcont₁ : ContinuousAt (fun z => |(G z).1.re|) (W q) :=
      (Complex.continuous_re.continuousAt.comp hG.fst).abs
    have hcont₂ : ContinuousAt (fun z => |(G z).2.1.re|) (W q) :=
      (Complex.continuous_re.continuousAt.comp hG.snd.fst).abs
    have hcont₃ : ContinuousAt (fun z => |(G z).2.2.re|) (W q) :=
      (Complex.continuous_re.continuousAt.comp hG.snd.snd).abs
    have h₁ := hcont₁.eventually_lt continuousAt_const (by rwa [hGe])
    have h₂ := hcont₂.eventually_lt continuousAt_const (by rwa [hGe])
    have h₃ := hcont₃.eventually_lt continuousAt_const (by rwa [hGe])
    let line : ℝ → ℂ := fun y => ⟨t, y⟩
    have hl : Continuous line := by
      change Continuous (fun y : ℝ => Complex.equivRealProdCLM.symm (t, y))
      fun_prop
    have heq : line (W q).im = W q := Complex.ext hqR.symm rfl
    have hlt : Tendsto line (𝓝 (W q).im) (𝓝 (W q)) := heq ▸ hl.continuousAt.tendsto
    filter_upwards [hlt.eventually hGa, hlt.eventually h₁, hlt.eventually h₂, hlt.eventually h₃]
      with y hy hy₁ hy₂ hy₃
    refine ⟨G (line y), ⟨hy.1, ?_, hy₁.le, hy₂.le, hy₃.le⟩, ?_⟩
    · rw [hy.2]
    · change (W (G (line y))).im = y
      rw [hy.2]
  have hpC : p ∈ C := by
    refine ⟨hp, rfl, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg t, abs_nonneg p.1.re, abs_nonneg p.2.1.re, abs_nonneg p.2.2.re]
  have hUniv : I = univ := IsClopen.eq_univ ⟨hIclosed, hIopen⟩ ⟨_, mem_image_of_mem _ hpC⟩
  have hbad : 3 * K + 1 ∈ I := by rw [hUniv]; exact mem_univ _
  obtain ⟨q, hq, he⟩ := hbad
  obtain ⟨hqD, hqR, hqa, hqb, hqc⟩ := hq
  have h := (box_bound (derived_mem hqD) hqa hqb hqc).1
  change (W q).im = 3 * K + 1 at he
  rw [hqR, he] at h
  have h' := le_abs_self (3 * K + 1)
  dsimp [K] at h' h
  linarith

end OMA.S_mo_511105

open OMA.S_mo_511105 in
theorem OMA.solution : type_of% @OMA.S_mo_511105.main := by
  letI : DiscreteTopology S := discreteTopology_of_noAccPts (fun p _ => no_acc p)
  let f : X → P := fun p => (p.val.2.1 + p.val.2.2, p.val.1 + p.val.2.2, p.val.1 + p.val.2.1)
  have hf : ∀ p, f p ∈ S := by
    intro p
    obtain ⟨⟨x, y, z⟩, h₁, h₂, h₃⟩ := p
    change F (x + z) = F (y + z) ∧ F (x + y) = F (y + z) ∧
      y + z + (x + z) + (x + y) = 2 * F (y + z)
    simp only [F, h₁, h₂, h₃]
    exact ⟨by ring, by ring, by ring⟩
  let g : X → S := fun p => ⟨f p, hf p⟩
  apply DiscreteTopology.of_continuous_injective (f := g)
  · apply Continuous.subtype_mk
    dsimp [f]
    fun_prop
  · intro p q he
    have h := congrArg Subtype.val he
    have ha := congrArg Prod.fst h
    have hb := congrArg (fun r : P => r.2.1) h
    have hc := congrArg (fun r : P => r.2.2) h
    change p.val.2.1 + p.val.2.2 = q.val.2.1 + q.val.2.2 at ha
    change p.val.1 + p.val.2.2 = q.val.1 + q.val.2.2 at hb
    change p.val.1 + p.val.2.1 = q.val.1 + q.val.2.1 at hc
    apply Subtype.ext
    exact Prod.ext (by linear_combination (hb + hc - ha) / 2)
      (Prod.ext (by linear_combination (ha + hc - hb) / 2)
        (by linear_combination (ha + hb - hc) / 2))
