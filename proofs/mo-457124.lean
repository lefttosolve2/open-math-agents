import OMAStatements.S_mo_457124

namespace OMA.S457

open MeasureTheory Set Filter

lemma L1 (g : ℝ → ℝ) (t0 t1 u v : ℝ) (ht : t0 ≤ t1) (hg : ContinuousOn g (Icc t0 t1))
    (huv : u ≤ v) (h0 : g t0 ≤ u) (h1 : v ≤ g t1) :
    ∃ s0 s1, t0 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ t1 ∧ g s0 = u ∧ g s1 = v ∧
      ∀ t ∈ Icc s0 s1, g t ∈ Icc u v := by
  set S1 := Icc t0 t1 ∩ g ⁻¹' Ici v with hS1
  have cS1 : IsClosed S1 := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have neS1 : S1.Nonempty := ⟨t1, ⟨ht, le_rfl⟩, h1⟩
  have bS1 : BddBelow S1 := ⟨t0, fun x hx => hx.1.1⟩
  set s1 := sInf S1
  have hs1 : s1 ∈ S1 := cS1.csInf_mem neS1 bS1
  obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hs1.1.1 (hg.mono (Icc_subset_Icc le_rfl hs1.1.2))
    (show v ∈ Icc (g t0) (g s1) from ⟨le_trans h0 huv, hs1.2⟩)
  have : s1 ≤ t' := csInf_le bS1 ⟨⟨ht'.1, ht'.2.trans hs1.1.2⟩, by simp [hgt']⟩
  have t'eq : t' = s1 := le_antisymm ht'.2 this
  have gs1 : g s1 = v := t'eq ▸ hgt'
  have below : ∀ t, t0 ≤ t → t < s1 → g t < v := by
    intro t h1t h2t
    by_contra hc
    push Not at hc
    have := csInf_le bS1 (show t ∈ S1 from ⟨⟨h1t, h2t.le.trans hs1.1.2⟩, hc⟩)
    linarith
  set S0 := Icc t0 s1 ∩ g ⁻¹' Iic u with hS0
  have cS0 : IsClosed S0 :=
    (hg.mono (Icc_subset_Icc le_rfl hs1.1.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have neS0 : S0.Nonempty := ⟨t0, ⟨le_rfl, hs1.1.1⟩, h0⟩
  have bS0 : BddAbove S0 := ⟨s1, fun x hx => hx.1.2⟩
  set s0 := sSup S0
  have hs0 : s0 ∈ S0 := cS0.csSup_mem neS0 bS0
  obtain ⟨t'', ht'', hgt''⟩ := intermediate_value_Icc hs0.1.2
    (hg.mono (Icc_subset_Icc hs0.1.1 hs1.1.2))
    (show u ∈ Icc (g s0) (g s1) from ⟨hs0.2, gs1 ▸ huv⟩)
  have : t'' ≤ s0 := le_csSup bS0 ⟨⟨hs0.1.1.trans ht''.1, ht''.2⟩, by simp [hgt'']⟩
  have t''eq : t'' = s0 := le_antisymm this ht''.1
  have gs0 : g s0 = u := t''eq ▸ hgt''
  have above : ∀ t, s0 < t → t ≤ s1 → u < g t := by
    intro t h1t h2t
    by_contra hc
    push Not at hc
    have := le_csSup bS0 (show t ∈ S0 from ⟨⟨hs0.1.1.trans h1t.le, h2t⟩, hc⟩)
    linarith
  refine ⟨s0, s1, hs0.1.1, hs0.1.2, hs1.1.2, gs0, gs1, ?_⟩
  intro t ht
  constructor
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, gs0]
    · exact (above t h ht.2).le
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, gs1]
    · exact (below t (hs0.1.1.trans ht.1) h).le

lemma L2 (g : ℝ → ℝ) (t0 t1 u v : ℝ) (hg : ContinuousOn g (uIcc t0 t1))
    (huv : u ≤ v) (h0 : g t0 ≤ u) (h1 : v ≤ g t1) :
    ∃ s0 ∈ uIcc t0 t1, ∃ s1 ∈ uIcc t0 t1, g s0 = u ∧ g s1 = v ∧
      ∀ t ∈ uIcc s0 s1, g t ∈ Icc u v := by
  rcases le_total t0 t1 with ht | ht
  · rw [uIcc_of_le ht] at hg
    obtain ⟨s0, s1, a, b, c, d, e, f⟩ := L1 g t0 t1 u v ht hg huv h0 h1
    refine ⟨s0, ?_, s1, ?_, d, e, ?_⟩
    · rw [uIcc_of_le ht]; exact ⟨a, b.trans c⟩
    · rw [uIcc_of_le ht]; exact ⟨a.trans b, c⟩
    · rw [uIcc_of_le b]; exact f
  · rw [uIcc_of_ge ht] at hg
    have hg' : ContinuousOn (fun t => g (-t)) (Icc (-t0) (-t1)) := by
      refine hg.comp continuousOn_neg ?_
      intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨s0, s1, a, b, c, d, e, f⟩ :=
      L1 (fun t => g (-t)) (-t0) (-t1) u v (by linarith) hg' huv (by simpa using h0)
        (by simpa using h1)
    refine ⟨-s0, ?_, -s1, ?_, d, e, ?_⟩
    · rw [uIcc_of_ge ht]; exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge ht]; exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge (by linarith)]
      intro t ht'
      have := f (-t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      simpa using this

def YC (γ : ℝ → ℝ × ℝ) (a c s : ℝ) : Prop :=
  ∃ t0 ∈ Icc (0:ℝ) (1/2), ∃ t1 ∈ Icc (0:ℝ) (1/2),
    (∀ t ∈ uIcc t0 t1, (γ t).1 ∈ Icc a (a+s) ∧ (γ t).2 ∈ Icc c (c+s)) ∧
    (γ t0).2 = c ∧ (γ t1).2 = c + s

noncomputable def Hm (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - σ * Real.cos (2*Real.pi*p.2/σ), p.2)

lemma cosN (σ : ℝ) (hσ : 0 < σ) (N : ℕ) :
    Real.cos (2*Real.pi*((N:ℝ)*(σ/2))/σ) = (-1)^N := by
  rw [show 2*Real.pi*((N:ℝ)*(σ/2))/σ = N*Real.pi by field_simp]
  exact Real.cos_nat_mul_pi N

lemma step (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Icc 0 (1/2))) (σ : ℝ) (hσ : 0 < σ)
    (j m : ℕ) (hm : m < 2) (a a' : ℝ) (h : YC γ a (j*σ) σ) (ha1 : a ≤ a') (ha2 : a' + σ/2 ≤ a + σ) :
    YC (fun t => (Hm σ (γ t)).swap) (((2*j+m : ℕ):ℝ)*(σ/2)) a' (σ/2) := by
  obtain ⟨t0, ht0, t1, ht1, hbox, hy0, hy1⟩ := h
  have sub : uIcc t0 t1 ⊆ Icc 0 (1/2) := uIcc_subset_Icc ht0 ht1
  have cy : ContinuousOn (fun t => (γ t).2) (uIcc t0 t1) :=
    (continuous_snd.comp_continuousOn hγ).mono sub
  set u : ℝ := ((2*j+m : ℕ):ℝ)*(σ/2) with hu
  have hjs : (j:ℝ)*σ ≤ u := by
    rw [hu]; push_cast; nlinarith
  have hjs2 : u + σ/2 ≤ (j:ℝ)*σ + σ := by
    rw [hu]; push_cast
    have : (m:ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hm
    nlinarith
  obtain ⟨s0, hs0, s1, hs1, gs0, gs1, hsbox⟩ :=
    L2 (fun t => (γ t).2) t0 t1 u (u + σ/2) cy (by linarith) (by rw [hy0]; exact hjs)
      (by rw [hy1]; exact hjs2)
  have sub2 : uIcc s0 s1 ⊆ uIcc t0 t1 := uIcc_subset_uIcc hs0 hs1
  set nx : ℝ → ℝ := fun t => (γ t).1 - σ * Real.cos (2*Real.pi*(γ t).2/σ) with hnx
  have cnx : ContinuousOn nx (uIcc s0 s1) := by
    have : ContinuousOn γ (uIcc s0 s1) := hγ.mono (sub2.trans sub)
    rw [hnx]
    apply ContinuousOn.sub (continuous_fst.comp_continuousOn this)
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuous_cos.comp_continuousOn
    apply ContinuousOn.div_const
    exact continuousOn_const.mul (continuous_snd.comp_continuousOn this)
  have c0 : Real.cos (2*Real.pi*(γ s0).2/σ) = (-1)^(2*j+m) := by
    rw [gs0, hu]; exact cosN σ hσ _
  have c1 : Real.cos (2*Real.pi*(γ s1).2/σ) = (-1)^(2*j+m+1) := by
    rw [gs1, hu]
    have := cosN σ hσ (2*j+m+1)
    rw [← this]; congr 1; push_cast; ring
  have x0 := (hbox s0 hs0).1
  have x1 := (hbox s1 hs1).1
  have key : ∃ r0 ∈ uIcc s0 s1, ∃ r1 ∈ uIcc s0 s1, nx r0 = a' ∧ nx r1 = a' + σ/2 ∧
      ∀ t ∈ uIcc r0 r1, nx t ∈ Icc a' (a' + σ/2) := by
    interval_cases m
    · have e0 : nx s0 ≤ a' := by
        simp only [hnx, c0]; simp [pow_mul]; linarith [x0.2]
      have e1 : a' + σ/2 ≤ nx s1 := by
        simp only [hnx, c1]; simp [pow_succ, pow_mul]; linarith [x1.1]
      exact L2 nx s0 s1 a' (a'+σ/2) cnx (by linarith) e0 e1
    · have e0 : a' + σ/2 ≤ nx s0 := by
        simp only [hnx, c0]; simp [pow_succ, pow_mul]; linarith [x0.1]
      have e1 : nx s1 ≤ a' := by
        simp only [hnx, c1]; simp [pow_succ, pow_mul]; linarith [x1.2]
      obtain ⟨r0, hr0, r1, hr1, h1, h2, h3⟩ :=
        L2 nx s1 s0 a' (a'+σ/2) (by rw [uIcc_comm]; exact cnx) (by linarith) e1 e0
      rw [uIcc_comm] at hr0 hr1
      exact ⟨r0, hr0, r1, hr1, h1, h2, h3⟩
  obtain ⟨r0, hr0, r1, hr1, gr0, gr1, hrbox⟩ := key
  have sub3 : uIcc r0 r1 ⊆ uIcc s0 s1 := uIcc_subset_uIcc hr0 hr1
  refine ⟨r0, sub (sub2 (sub3 left_mem_uIcc)), r1, sub (sub2 (sub3 right_mem_uIcc)), ?_, gr0, gr1⟩
  intro t ht
  exact ⟨hsbox t (sub3 ht), hrbox t ht⟩

noncomputable def sg (k : ℕ) : ℝ := (1/2:ℝ)^(k+1)

lemma sg_pos (k : ℕ) : 0 < sg k := by unfold sg; positivity

lemma sg_succ (k : ℕ) : sg (k+1) = sg k / 2 := by unfold sg; ring

noncomputable def T : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | k+1 => fun p => (Hm (sg k) (T k p)).swap

lemma Hm_cont (σ : ℝ) : Continuous (Hm σ) := by
  unfold Hm; fun_prop

lemma T_cont (k : ℕ) : Continuous (T k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact continuous_swap.comp ((Hm_cont _).comp ih)

def Q : Set (ℝ × ℝ) := Icc 0 (1/2) ×ˢ Icc 0 (1/2)

def Inv (k : ℕ) : Prop := ∀ q ∈ Q, ∃ i j : ℕ,
  q.1 ∈ Icc (i*sg k) (i*sg k + sg k) ∧ q.2 ∈ Icc (j*sg k) (j*sg k + sg k) ∧
  YC (fun t => T k (0,t)) (i*sg k) (j*sg k) (sg k)

lemma pick (x s : ℝ) (b : ℕ) (hx : x ∈ Icc (b*s) (b*s+s)) :
    ∃ r < 2, x ∈ Icc (((2*b+r:ℕ):ℝ)*(s/2)) (((2*b+r:ℕ):ℝ)*(s/2) + s/2) := by
  by_cases h : x ≤ b*s + s/2
  · refine ⟨0, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith [hx.1]
  · refine ⟨1, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith [hx.2]

lemma inv_all (k : ℕ) : Inv k := by
  induction k with
  | zero =>
    intro q hq
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simpa [sg] using hq.1
    · simpa [sg] using hq.2
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, 1/2, ⟨by norm_num, le_rfl⟩, ?_, ?_, ?_⟩
      · intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        simp [T, sg]
        simpa using ht
      · simp [T]
      · simp [T, sg]
  | succ k ih =>
    intro q hq
    have hq' : q.swap ∈ Q := ⟨hq.2, hq.1⟩
    obtain ⟨i, j, hi, hj, hyc⟩ := ih q.swap hq'
    obtain ⟨r, hr, hr'⟩ := pick q.2 (sg k) i hi
    obtain ⟨m, hm, hm'⟩ := pick q.1 (sg k) j hj
    have hcont : ContinuousOn (fun t => T k (0,t)) (Icc 0 (1/2)) :=
      ((T_cont k).comp (by fun_prop)).continuousOn
    have hs := step (fun t => T k (0,t)) hcont (sg k) (sg_pos k) j m hm (i * sg k)
      (((2*i+r:ℕ):ℝ)*(sg k/2)) hyc
      (by push_cast; have := sg_pos k; nlinarith)
      (by push_cast; have := sg_pos k; have : (r:ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hr
          nlinarith)
    refine ⟨2*j+m, 2*i+r, ?_, ?_, ?_⟩
    · rw [sg_succ]; exact hm'
    · rw [sg_succ]; exact hr'
    · rw [sg_succ]; exact hs

lemma near (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Q) :
    ∃ t ∈ Icc (0:ℝ) (1/2), dist (T k (0,t)) q ≤ sg k := by
  obtain ⟨i, j, hi, hj, t0, ht0, t1, ht1, hbox, -, -⟩ := inv_all k q hq
  refine ⟨t0, ht0, ?_⟩
  have hb := hbox t0 left_mem_uIcc
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le <;> rw [abs_le]
  · constructor <;> linarith [hb.1.1, hb.1.2, hi.1, hi.2]
  · constructor <;> linarith [hb.2.1, hb.2.2, hj.1, hj.2]

noncomputable def U (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := if Even k then T k p else (T k p).swap

lemma U_cont (k : ℕ) : Continuous (U k) := by
  unfold U
  by_cases h : Even k
  · simp only [h, if_true]; exact T_cont k
  · simp only [h, if_false]; exact continuous_swap.comp (T_cont k)

lemma U_step (k : ℕ) (p : ℝ × ℝ) : ‖U (k+1) p - U k p‖ ≤ sg k := by
  have hs := (sg_pos k).le
  have hc : |sg k * Real.cos (2 * Real.pi * (T k p).2 / sg k)| ≤ sg k := by
    rw [abs_mul, abs_of_pos (sg_pos k)]
    exact mul_le_of_le_one_right hs (Real.abs_cos_le_one _)
  by_cases h : Even k
  · have h' : ¬ Even (k+1) := by simpa [Nat.even_add_one] using h
    simp only [U, h, h', if_true, if_false, T, Prod.swap_swap]
    rw [Prod.norm_def]
    simp [Hm]
    exact ⟨by simpa using hc, hs⟩
  · have h' : Even (k+1) := by simpa [Nat.even_add_one] using h
    simp only [U, h, h', if_true, if_false, T]
    rw [Prod.norm_def]
    simp [Hm]
    exact ⟨hs, by simpa using hc⟩

lemma U_zero (p : ℝ × ℝ) : U 0 p = p := by simp [U, T]

noncomputable def F (p : ℝ × ℝ) : ℝ × ℝ := p + ∑' n, (U (n+1) p - U n p)

lemma sg_summable : Summable sg := by
  unfold sg
  have := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
  exact this.congr (fun n => by ring)

lemma U_unif : TendstoUniformly U F atTop := by
  have hT := tendstoUniformly_tsum_nat (f := fun n p => U (n+1) p - U n p) sg_summable U_step
  rw [Metric.tendstoUniformly_iff] at hT ⊢
  intro ε hε
  filter_upwards [hT ε hε] with n hn x
  have e1 : U n x = x + ∑ i ∈ Finset.range n, (U (i+1) x - U i x) := by
    rw [Finset.sum_range_sub (fun i => U i x), U_zero]; abel
  rw [e1, F, dist_add_left]
  exact hn x

def Good (g : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ), MeasurePreserving e volume volume ∧ ∀ p, e p = g p

lemma Good_comp {g h : ℝ × ℝ → ℝ × ℝ} (hg : Good g) (hh : Good h) : Good (fun p => h (g p)) := by
  obtain ⟨e, he, he'⟩ := hg
  obtain ⟨e', hee, hee'⟩ := hh
  exact ⟨e.trans e', he.trans hee, fun p => by simp [he', hee']⟩

lemma Good_swap : Good (fun p : ℝ × ℝ => p.swap) :=
  ⟨MeasurableEquiv.prodComm, by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap, fun p => rfl⟩

noncomputable def HmE (σ : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := Hm σ
  invFun p := (p.1 + σ * Real.cos (2*Real.pi*p.2/σ), p.2)
  left_inv p := by simp [Hm]
  right_inv p := by simp [Hm]
  measurable_toFun := (Hm_cont σ).measurable
  measurable_invFun := by
    show Measurable (fun p : ℝ × ℝ => (p.1 + σ * Real.cos (2*Real.pi*p.2/σ), p.2))
    apply Continuous.measurable; fun_prop

lemma Good_Hm (σ : ℝ) : Good (Hm σ) := by
  have K : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - σ * Real.cos (2*Real.pi*p.1/σ)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    refine (MeasurePreserving.id volume).skew_product
      (g := fun y x => x - σ * Real.cos (2*Real.pi*y/σ)) ?_ ?_
    · apply Continuous.measurable; fun_prop
    · exact Filter.Eventually.of_forall fun y => map_sub_right_eq_self volume _
  have sw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have := sw.comp (K.comp sw)
  refine ⟨HmE σ, ?_, fun p => rfl⟩
  convert this using 1
  funext p
  simp [HmE, Hm]

lemma Good_T (k : ℕ) : Good (T k) := by
  induction k with
  | zero => exact ⟨MeasurableEquiv.refl _, MeasurePreserving.id volume, fun p => rfl⟩
  | succ k ih =>
    show Good (fun p => (Hm (sg k) (T k p)).swap)
    exact Good_comp (h := fun p => p.swap) (Good_comp ih (Good_Hm (sg k))) Good_swap

lemma Good_U (k : ℕ) : Good (U k) := by
  by_cases h : Even k
  · obtain ⟨e, he, he'⟩ := Good_T k
    exact ⟨e, he, fun p => by simp [U, h, he']⟩
  · obtain ⟨e, he, he'⟩ := Good_comp (h := fun p => p.swap) (Good_T k) Good_swap
    exact ⟨e, he, fun p => by simp [U, h, he']⟩

lemma Hm_diff (σ : ℝ) : Differentiable ℝ (Hm σ) := by
  unfold Hm; fun_prop

lemma T_diff (k : ℕ) : Differentiable ℝ (T k) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    have h2 := (Hm_diff (sg k)).comp ih
    show Differentiable ℝ (fun p => ((Hm (sg k) ∘ T k) p).swap)
    exact (differentiable_snd.comp h2).prodMk (differentiable_fst.comp h2)

lemma U_diff (k : ℕ) : Differentiable ℝ (U k) := by
  by_cases h : Even k
  · have : U k = T k := by funext p; simp [U, h]
    rw [this]; exact T_diff k
  · have : U k = fun p => (T k p).swap := by funext p; simp [U, h]
    rw [this]
    have h2 := T_diff k
    exact (differentiable_snd.comp h2).prodMk (differentiable_fst.comp h2)

lemma near_U (k : ℕ) (q : ℝ × ℝ) (hq : q ∈ Q) :
    ∃ t ∈ Icc (0:ℝ) (1/2), dist (U k (0,t)) q ≤ sg k := by
  by_cases h : Even k
  · obtain ⟨t, ht, hd⟩ := near k q hq
    exact ⟨t, ht, by simpa [U, h] using hd⟩
  · obtain ⟨t, ht, hd⟩ := near k q.swap ⟨hq.2, hq.1⟩
    refine ⟨t, ht, ?_⟩
    simp only [U, h, if_false]
    rw [Prod.dist_eq] at hd ⊢
    simpa [max_comm] using hd

lemma cover : Q ⊆ F '' ({(0:ℝ)} ×ˢ Icc 0 (1/2)) := by
  have hFc : Continuous F := U_unif.continuous (Frequently.of_forall fun k => U_cont k)
  have hcl : IsClosed (F '' ({(0:ℝ)} ×ˢ Icc 0 (1/2))) :=
    ((isCompact_singleton.prod isCompact_Icc).image hFc).isClosed
  intro q hq
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have h1 := Metric.tendstoUniformly_iff.1 U_unif (ε/2) (by linarith)
  have h2 : ∀ᶠ k in atTop, sg k < ε/2 := by
    have : Tendsto sg atTop (nhds 0) := by
      unfold sg
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
      exact this.comp (tendsto_add_atTop_nat 1)
    exact this.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  obtain ⟨t, ht, hd⟩ := near_U k q hq
  refine ⟨F (0,t), ⟨(0,t), ⟨rfl, ht⟩, rfl⟩, ?_⟩
  calc dist q (F (0,t)) ≤ dist q (U k (0,t)) + dist (U k (0,t)) (F (0,t)) := dist_triangle _ _ _
    _ < ε/2 + ε/2 := by
        have := hk1 (0,t)
        rw [dist_comm] at hd this
        exact add_lt_add_of_le_of_lt (hd.trans hk2.le) this
    _ = ε := by ring

abbrev ιE : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

lemma transport (g : ℝ × ℝ → ℝ × ℝ) (hg : Good g) :
    Function.Injective (fun p : Fin 2 → ℝ => ιE.symm (g (ιE p))) ∧
    OMA.S_mo_457124.PreservesImageVolume (n := 2) (fun p => ιE.symm (g (ιE p))) := by
  obtain ⟨e, he, he'⟩ := hg
  set E := ιE.trans (e.trans ιE.symm) with hE
  have hEf : (fun p : Fin 2 → ℝ => ιE.symm (g (ιE p))) = E := by
    funext p; simp [hE, he']
  have hι := volume_preserving_finTwoArrow ℝ
  have hEm : MeasurePreserving E volume volume := hι.trans (he.trans (hι.symm _))
  rw [hEf]
  refine ⟨E.injective, ?_⟩
  intro A _ hA
  rw [MeasurableEquiv.image_eq_preimage_symm]
  have hs := hEm.symm E
  exact ⟨hA.preimage hs.quasiMeasurePreserving, hs.measure_preimage hA⟩

lemma ιE_symm_lip : LipschitzWith 1 (ιE.symm) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Prod.dist_eq]
  fin_cases i
  · simp [MeasurableEquiv.finTwoArrow]
  · simp [MeasurableEquiv.finTwoArrow]

end OMA.S457

open OMA.S457 MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_457124.main := by
  refine ⟨2, by norm_num, fun k p => ιE.symm (U k (ιE p)), fun p => ιE.symm (F (ιE p)), ?_, ?_, ?_⟩
  · intro k
    obtain ⟨hinj, hpres⟩ := transport (U k) (Good_U k)
    refine ⟨hinj.injOn, ?_, hpres⟩
    apply Differentiable.differentiableOn
    have hU := U_diff k
    have : (fun p : Fin 2 → ℝ => ιE.symm (U k (ιE p))) =
        fun p => ![(U k (p 0, p 1)).1, (U k (p 0, p 1)).2] := by
      funext p; simp [MeasurableEquiv.finTwoArrow]
    show Differentiable ℝ (fun p : Fin 2 → ℝ => ιE.symm (U k (ιE p)))
    rw [this, differentiable_pi]
    intro i
    fin_cases i
    · simp; fun_prop
    · simp; fun_prop
  · apply TendstoUniformly.tendstoUniformlyOn
    exact ιE_symm_lip.uniformContinuous.comp_tendstoUniformly (U_unif.comp ιE)
  · intro hP
    set E0 : Set (Fin 2 → ℝ) := ιE ⁻¹' ({(0:ℝ)} ×ˢ Icc 0 (1/2)) with hE0
    have hι := volume_preserving_finTwoArrow ℝ
    have hmeas : MeasurableSet ({(0:ℝ)} ×ˢ Icc (0:ℝ) (1/2)) :=
      (measurableSet_singleton 0).prod measurableSet_Icc
    have hsub : E0 ⊆ OMA.S_mo_457124.unitBall 2 := by
      intro p hp
      simp only [hE0, mem_preimage, mem_prod, mem_singleton_iff, mem_Icc] at hp
      simp only [OMA.S_mo_457124.unitBall, mem_setOf_eq, Fin.sum_univ_two]
      have h0 : p 0 = 0 := by simpa [MeasurableEquiv.finTwoArrow] using hp.1
      have h1 : p 1 ∈ Icc (0:ℝ) (1/2) := by simpa [MeasurableEquiv.finTwoArrow] using hp.2
      rw [h0]; nlinarith [h1.1, h1.2]
    obtain ⟨-, hv⟩ := hP E0 hsub (hmeas.preimage ιE.measurable).nullMeasurableSet
    have hv0 : volume E0 = 0 := by
      rw [hE0, hι.measure_preimage hmeas.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hcov : ιE ⁻¹' Q ⊆ (fun p => ιE.symm (F (ιE p))) '' E0 := by
      intro p hp
      obtain ⟨x, hx, hFx⟩ := cover hp
      refine ⟨ιE.symm x, by simpa [hE0] using hx, ?_⟩
      simp only [MeasurableEquiv.apply_symm_apply, hFx, MeasurableEquiv.symm_apply_apply]
    have hQ : volume (ιE ⁻¹' Q) ≠ 0 := by
      show volume (ιE ⁻¹' (Icc (0:ℝ) (1/2) ×ˢ Icc (0:ℝ) (1/2))) ≠ 0
      rw [hι.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num
    apply hQ
    have := measure_mono (μ := volume) hcov
    rw [hv, hv0] at this
    exact le_antisymm this (zero_le)
