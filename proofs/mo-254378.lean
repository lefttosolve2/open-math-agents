import OMAStatements.S_mo_254378

namespace OMA.S_mo_254378

open scoped Nat
open Filter Topology

lemma flow_add (a p : ℝ) (i : I) (s t x : ℝ) :
    flow a p i s (flow a p i t x) = flow a p i (s+t) x := by
  unfold flow
  split_ifs
  · rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · have : Real.exp (-(s+t)) = Real.exp (-s) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring

lemma flow_zero (a p : ℝ) (i : I) (x : ℝ) : flow a p i 0 x = x := by
  unfold flow; split_ifs <;> simp

lemma continuous_flow (a p : ℝ) (i : I) :
    Continuous (fun z : ℝ × ℝ => flow a p i z.1 z.2) := by
  unfold flow; split_ifs <;> fun_prop

lemma hasDerivAt_flow (a p : ℝ) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s => flow a p i s ξ) (velo a p i (flow a p i t ξ)) t := by
  unfold flow velo
  split_ifs
  · have h1 : HasDerivAt (fun s => -(1+a)*s) (-(1+a)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1+a))
    have := (h1.exp).mul_const ξ
    exact this.congr_deriv (by ring)
  · have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := by
      simpa using (hasDerivAt_neg t)
    have := ((h1.exp).mul_const (ξ - p)).const_add p
    exact this.congr_deriv (by ring)

lemma int_abs_pow (n : ℕ) (t : ℝ) :
    |∫ s in (0:ℝ)..t, |s|^n| = |t|^(n+1)/(n+1) := by
  rcases le_or_gt 0 t with ht | ht
  · have : ∫ s in (0:ℝ)..t, |s|^n = ∫ s in (0:ℝ)..t, s^n := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      simp [abs_of_nonneg hs.1]
    rw [this, integral_pow, abs_of_nonneg ht]
    have : (0:ℝ) ≤ t^(n+1) := by positivity
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero]
    rw [abs_of_nonneg (by positivity)]
  · have : ∫ s in (0:ℝ)..t, |s|^n = ∫ s in (0:ℝ)..t, (-1)^n * s^n := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge ht.le] at hs
      simp only
      rw [abs_of_nonpos hs.2, neg_pow]
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    rw [abs_mul, abs_div, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero, abs_pow]
    rw [abs_of_pos (by positivity : (0:ℝ) < n+1)]

lemma int_pow_bound (f : ℝ → ℝ) (D : ℝ) (hD : 0 ≤ D) (n : ℕ) (t : ℝ)
    (hb : ∀ s ∈ Set.uIoc 0 t, |f s| ≤ D * |s|^n) :
    |∫ s in (0:ℝ)..t, f s| ≤ D * |t|^(n+1)/(n+1) := by
  have h := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := MeasureTheory.volume)
    (a := 0) (b := t) (f := f) (g := fun s => D * |s|^n)
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc (fun s hs => hb s hs))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul, abs_mul, int_abs_pow, abs_of_nonneg hD] at h
  simpa [mul_div_assoc] using h

lemma u_summable (L K R : ℝ) : Summable (fun n : ℕ => L * (K*R)^n / n !) := by
  have := (Real.summable_pow_div_factorial (K*R)).mul_left L
  simpa [mul_div_assoc] using this

lemma pow_bound_mono (L K : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) {s R : ℝ}
    (hs : |s| ≤ R) : L * (K*|s|)^n / n ! ≤ L * (K*R)^n / n ! := by
  have h1 : (K*|s|)^n ≤ (K*R)^n :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs hK) n
  have := mul_le_mul_of_nonneg_left h1 hL
  exact div_le_div_of_nonneg_right this (by positivity)

lemma series_summable (h r : ℕ → ℝ → ℝ) (L K : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hs : ∀ n y, h (n+1) y = ∫ s in (0:ℝ)..y, r n s)
    (hb : ∀ n s, |r n s| ≤ L * (K*|s|)^n / n !) (y : ℝ) :
    Summable (fun n => h n y) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((u_summable L K |y|).mul_right |y|) ?_
  intro n
  rw [hs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
    (C := L * (K*|y|)^n / n !) (f := r n) (by
      intro x hx
      refine (hb n x).trans (pow_bound_mono L K hK hL n ?_)
      rcases le_or_gt 0 y with hy | hy
      · rw [Set.uIoc_of_le hy] at hx
        rw [abs_of_pos hx.1, abs_of_nonneg hy]; exact hx.2
      · rw [Set.uIoc_of_ge hy.le] at hx
        rw [abs_of_neg hy, abs_of_nonpos hx.2]; linarith [hx.1])
  simpa using this

lemma series_hasDerivAt (h r : ℕ → ℝ → ℝ) (c L K : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h0 : ∀ y, h 0 y = c)
    (hs : ∀ n y, h (n+1) y = ∫ s in (0:ℝ)..y, r n s)
    (hr : ∀ n, Continuous (r n))
    (hb : ∀ n s, |r n s| ≤ L * (K*|s|)^n / n !) (y : ℝ) :
    HasDerivAt (fun y => ∑' n, h n y) (∑' n, r n y) y := by
  have hsum := series_summable h r L K hK hL hs hb
  have e : (fun y => ∑' n, h n y) = fun y => c + ∑' n, h (n+1) y := by
    funext y
    rw [(hsum y).tsum_eq_zero_add, h0]
  rw [e]
  apply HasDerivAt.const_add
  set R := |y| + 1
  apply hasDerivAt_tsum_of_isPreconnected (u := fun n => L * (K*R)^n / n !) (t := Set.Ioo (-R) R)
    (y₀ := 0) (u_summable L K R) isOpen_Ioo isPreconnected_Ioo
  · intro n z _
    have : h (n+1) = fun u => ∫ x in (0:ℝ)..u, r n x := funext (hs n)
    rw [this]
    exact ((hr n).integral_hasStrictDerivAt 0 z).hasDerivAt
  · intro n z hz
    refine (hb n z).trans (pow_bound_mono L K hK hL n ?_)
    exact (abs_lt.2 ⟨hz.1, hz.2⟩).le
  · constructor <;> linarith [abs_nonneg y]
  · simp [hs]
  · constructor <;> linarith [neg_abs_le y, le_abs_self y]

lemma row_bound (A : Coeff) (U : Field) (M : ℝ) (hAb : ∀ i j x, |A i j x| ≤ M) (i : I)
    (z : ℝ × ℝ) : |row A U i z| ≤ M * (|U 0 z| + |U 1 z|) := by
  unfold row
  calc |A i 0 z.2 * U 0 z + A i 1 z.2 * U 1 z|
      ≤ |A i 0 z.2| * |U 0 z| + |A i 1 z.2| * |U 1 z| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * |U 0 z| + M * |U 1 z| := by
        gcongr
        · exact hAb _ _ _
        · exact hAb _ _ _
    _ = _ := by ring

lemma row_cont {X : Type*} [TopologicalSpace X] (A : Coeff) (U : Field)
    (hA : ∀ i j, Continuous (A i j)) (hU : ∀ i, Continuous (U i)) (i : I)
    (γ : X → ℝ × ℝ) (hγ : Continuous γ) : Continuous (fun x => row A U i (γ x)) := by
  unfold row
  have h1 := hA i 0; have h2 := hA i 1; have h3 := hU 0; have h4 := hU 1
  fun_prop

lemma term_succ (a p : ℝ) (A : Coeff) (G : Trace) (n : ℕ) (i : I) (t x : ℝ) :
    term a p A G (n+1) i (t,x) =
      ∫ s in (0:ℝ)..t, row A (term a p A G n) i (s, flow a p i (s-t) x) := rfl

lemma term_zero (a p : ℝ) (A : Coeff) (G : Trace) (i : I) (t x : ℝ) :
    term a p A G 0 i (t,x) = G i (flow a p i (-t) x) := rfl

lemma term_cont (a p : ℝ) (A : Coeff) (G : Trace) (hA : ∀ i j, Continuous (A i j))
    (hG : ∀ i, Continuous (G i)) (n : ℕ) : ∀ i, Continuous (term a p A G n i) := by
  induction n with
  | zero =>
    intro i
    have e : term a p A G 0 i = fun z => G i (flow a p i (-z.1) z.2) := by
      funext ⟨t, x⟩; rfl
    rw [e]
    exact (hG i).comp ((continuous_flow a p i).comp (by fun_prop : Continuous
      (fun z : ℝ × ℝ => ((-z.1, z.2) : ℝ × ℝ))))
  | succ n ih =>
    intro i
    have e : term a p A G (n+1) i = fun z => ∫ s in (0:ℝ)..z.1,
        row A (term a p A G n) i (s, flow a p i (s-z.1) z.2) := by
      funext ⟨t, x⟩; rfl
    rw [e]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : ℝ × ℝ) (s : ℝ) => row A (term a p A G n) i (s, flow a p i (s-z.1) z.2))
    · apply row_cont A _ hA ih i
      have := (continuous_flow a p i).comp (by fun_prop : Continuous
        (fun w : (ℝ × ℝ) × ℝ => ((w.2 - w.1.1, w.1.2) : ℝ × ℝ)))
      exact Continuous.prodMk continuous_snd this
    · fun_prop

lemma term_bound (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C) (n : ℕ) :
    ∀ i t x, |term a p A G n i (t,x)| ≤ (2*M*|t|)^n / n ! * C := by
  induction n with
  | zero => intro i t x; simpa [term_zero] using hGb _ _
  | succ n ih =>
    intro i t x
    rw [term_succ]
    have := int_pow_bound (fun s => row A (term a p A G n) i (s, flow a p i (s-t) x))
      (C * (2*M)^(n+1) / n !) (by positivity) n t (by
        intro s _
        refine (row_bound A _ M hAb i _).trans ?_
        have h0 := ih 0 s (flow a p i (s-t) x)
        have h1 := ih 1 s (flow a p i (s-t) x)
        calc M * (|term a p A G n 0 (s, flow a p i (s-t) x)| +
              |term a p A G n 1 (s, flow a p i (s-t) x)|)
            ≤ M * ((2*M*|s|)^n / n ! * C + (2*M*|s|)^n / n ! * C) := by gcongr
          _ = C * (2*M)^(n+1) / n ! * |s|^n := by rw [mul_pow]; ring)
    refine this.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

lemma term_summable (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C) (i : I) (z : ℝ × ℝ) :
    Summable (fun n => term a p A G n i z) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2*M*|z.1|)).mul_right C) ?_
  intro n
  exact term_bound a p A G M C hM hC hAb hGb n i z.1 z.2

lemma series_cont (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hG : ∀ i, Continuous (G i))
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C) (i : I) :
    Continuous (series a p A G i) := by
  rw [continuous_iff_continuousAt]
  intro z
  set R := |z.1| + 1
  have hopen : IsOpen {w : ℝ × ℝ | |w.1| < R} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hc : ContinuousOn (series a p A G i) {w : ℝ × ℝ | |w.1| < R} := by
    apply continuousOn_tsum (u := fun n => (2*M*R)^n / n ! * C)
    · intro n; exact (term_cont a p A G hA hG n i).continuousOn
    · exact (Real.summable_pow_div_factorial (2*M*R)).mul_right C
    · intro n w hw
      refine (term_bound a p A G M C hM hC hAb hGb n i w.1 w.2).trans ?_
      have hw' : |w.1| ≤ R := le_of_lt hw
      gcongr
  exact hc.continuousAt (hopen.mem_nhds (by simp [R]))

lemma series_zero (a p : ℝ) (A : Coeff) (G : Trace) (i : I) (x : ℝ) :
    series a p A G i (0,x) = G i x := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [term_zero, flow_zero]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [term_succ]

lemma series_char (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hG : ∀ i, Continuous (G i))
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C) (i : I) (ξ t : ℝ) :
    HasDerivAt (fun s ↦ series a p A G i (s,flow a p i s ξ))
      (row A (series a p A G) i (t,flow a p i t ξ)) t := by
  have key := series_hasDerivAt (fun n s => term a p A G n i (s, flow a p i s ξ))
    (fun n s => row A (term a p A G n) i (s, flow a p i s ξ)) (G i ξ) (2*M*C) (2*M)
    (by positivity) (by positivity)
    (by intro y; simp [term_zero, flow_add, flow_zero])
    (by
      intro n y
      rw [term_succ]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [flow_add, sub_add_cancel])
    (by
      intro n
      apply row_cont A _ hA (term_cont a p A G hA hG n) i
      exact Continuous.prodMk continuous_id
        ((continuous_flow a p i).comp (by fun_prop : Continuous
          (fun s : ℝ => ((s, ξ) : ℝ × ℝ)))))
    (by
      intro n s
      refine (row_bound A _ M hAb i _).trans ?_
      have h0 := term_bound a p A G M C hM hC hAb hGb n 0 s (flow a p i s ξ)
      have h1 := term_bound a p A G M C hM hC hAb hGb n 1 s (flow a p i s ξ)
      calc M * (|term a p A G n 0 (s, flow a p i s ξ)| + |term a p A G n 1 (s, flow a p i s ξ)|)
          ≤ M * ((2*M*|s|)^n / n ! * C + (2*M*|s|)^n / n ! * C) := by gcongr
        _ = 2*M*C * (2*M*|s|)^n / n ! := by ring)
    t
  refine key.congr_deriv ?_
  unfold row series
  have s0 := term_summable a p A G M C hM hC hAb hGb 0 (t, flow a p i t ξ)
  have s1 := term_summable a p A G M C hM hC hAb hGb 1 (t, flow a p i t ξ)
  rw [(s0.mul_left _).tsum_add (s1.mul_left _), tsum_mul_left, tsum_mul_left]

lemma series_pde (a p : ℝ) (A : Coeff) (G : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hG : ∀ i, Continuous (G i))
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C) (i : I) (t x : ℝ)
    (hd : DifferentiableAt ℝ (series a p A G i) (t,x)) :
    fderiv ℝ (series a p A G i) (t,x) (1,velo a p i x) = row A (series a p A G) i (t,x) := by
  set ξ := flow a p i (-t) x
  have hx : flow a p i t ξ = x := by simp [ξ, flow_add, flow_zero]
  have hγ : HasDerivAt (fun s => ((s, flow a p i s ξ) : ℝ × ℝ)) (1, velo a p i x) t := by
    have := (hasDerivAt_id t).prodMk (hasDerivAt_flow a p i ξ t)
    rw [hx] at this; exact this
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq t hγ (by rw [hx])
  have h2 := series_char a p A G M C hM hC hA hG hAb hGb i ξ t
  rw [hx] at h2
  exact h1.unique h2

lemma clip_mem {l r : ℝ} (h : l ≤ r) (x : ℝ) : clip l r x ∈ Set.Icc l r := by
  unfold clip
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma clip_eq {l r x : ℝ} (hx : x ∈ Set.Icc l r) : clip l r x = x := by
  unfold clip; rw [min_eq_right hx.2, max_eq_right hx.1]

lemma continuous_clip (l r : ℝ) : Continuous (clip l r) := by
  unfold clip
  exact continuous_const.max (continuous_const.min continuous_id)

lemma clip_cont_bdd {l r : ℝ} (h : l ≤ r) (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc l r)) :
    Continuous (fun x => f (clip l r x)) ∧ ∃ M, ∀ x, |f (clip l r x)| ≤ M := by
  refine ⟨hf.comp_continuous (continuous_clip l r) (fun x => clip_mem h x), ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM _ (clip_mem h x)⟩

lemma uniform_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → ℝ → ℝ)
    (h : ∀ i j, ∃ M, ∀ x, |F i j x| ≤ M) : ∃ M, 0 ≤ M ∧ ∀ i j x, |F i j x| ≤ M := by
  choose Mf hMf using h
  refine ⟨∑ i, ∑ j, |Mf i j|, by positivity, fun i j x => (hMf i j x).trans ((le_abs_self _).trans ?_)⟩
  calc |Mf i j| ≤ ∑ j, |Mf i j| :=
        Finset.single_le_sum (f := fun j => |Mf i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, |Mf i j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |Mf i j|) (fun _ _ => by positivity)
          (Finset.mem_univ i)

lemma mode_cont (B : Coeff) (v : I → ℝ) (hB : ∀ i j, Continuous (B i j)) (n : ℕ) :
    ∀ i, Continuous (modeTerm B v n i) := by
  induction n with
  | zero => intro i; exact continuous_const
  | succ n ih =>
    intro i
    have hf : Continuous (fun s => B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s) := by
      have := hB i 0; have := hB i 1; have := ih 0; have := ih 1; fun_prop
    rw [continuous_iff_continuousAt]
    intro x
    exact (hf.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt

lemma mode_bound (B : Coeff) (v : I → ℝ) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hBb : ∀ i j x, |B i j x| ≤ M) (hv : ∀ i, |v i| ≤ C) (n : ℕ) :
    ∀ i y, |modeTerm B v n i y| ≤ (2*M*|y|)^n / n ! * C := by
  induction n with
  | zero => intro i y; simpa [modeTerm] using hv i
  | succ n ih =>
    intro i y
    show |∫ s in (0:ℝ)..y, B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s| ≤ _
    have := int_pow_bound (fun s => B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s)
      (C * (2*M)^(n+1) / n !) (by positivity) n y (by
        intro s _
        have h0 := ih 0 s
        have h1 := ih 1 s
        calc |B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s|
            ≤ |B i 0 s| * |modeTerm B v n 0 s| + |B i 1 s| * |modeTerm B v n 1 s| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ M * ((2*M*|s|)^n / n ! * C) + M * ((2*M*|s|)^n / n ! * C) := by
              gcongr
              · exact hBb _ _ _
              · exact hBb _ _ _
          _ = C * (2*M)^(n+1) / n ! * |s|^n := by rw [mul_pow]; ring)
    refine this.trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

lemma mode_series (B : Coeff) (v : I → ℝ) (hB : ∀ i j, Continuous (B i j)) (M : ℝ) (hM : 0 ≤ M)
    (hBb : ∀ i j x, |B i j x| ≤ M) (i : I) :
    (∀ y, Summable (fun n => modeTerm B v n i y)) ∧
    (∀ y, HasDerivAt (fun y => ∑' n, modeTerm B v n i y)
      (B i 0 y * ∑' n, modeTerm B v n 0 y + B i 1 y * ∑' n, modeTerm B v n 1 y) y) := by
  set C := |v 0| + |v 1|
  have hC : 0 ≤ C := by positivity
  have hv : ∀ i, |v i| ≤ C := by
    intro i; fin_cases i
    · simp [C]
    · simp [C]
  have hb : ∀ n s, |B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s|
      ≤ 2*M*C * (2*M*|s|)^n / n ! := by
    intro n s
    have h0 := mode_bound B v M C hM hC hBb hv n 0 s
    have h1 := mode_bound B v M C hM hC hBb hv n 1 s
    calc |B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s|
        ≤ |B i 0 s| * |modeTerm B v n 0 s| + |B i 1 s| * |modeTerm B v n 1 s| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * ((2*M*|s|)^n / n ! * C) + M * ((2*M*|s|)^n / n ! * C) := by
          gcongr
          · exact hBb _ _ _
          · exact hBb _ _ _
      _ = _ := by ring
  have hs : ∀ n y, modeTerm B v (n+1) i y =
      ∫ s in (0:ℝ)..y, B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s := fun _ _ => rfl
  have hsum : ∀ j y, Summable (fun n => modeTerm B v n j y) := by
    intro j y
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2*M*|y|)).mul_right C) ?_
    intro n
    exact mode_bound B v M C hM hC hBb hv n j y
  refine ⟨hsum i, fun y => ?_⟩
  have key := series_hasDerivAt (fun n y => modeTerm B v n i y)
    (fun n s => B i 0 s * modeTerm B v n 0 s + B i 1 s * modeTerm B v n 1 s) (v i) (2*M*C) (2*M)
    (by positivity) (by positivity) (fun _ => rfl) hs
    (by
      intro n
      have := hB i 0; have := hB i 1; have := mode_cont B v hB n 0; have := mode_cont B v hB n 1
      fun_prop)
    hb y
  refine key.congr_deriv ?_
  rw [((hsum 0 y).mul_left _).tsum_add ((hsum 1 y).mul_left _), tsum_mul_left, tsum_mul_left]


lemma series_uniq (a p l r : ℝ) (A A₀ : Coeff) (G g : Trace) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hA : ∀ i j, Continuous (A i j)) (hG : ∀ i, Continuous (G i))
    (hAb : ∀ i j x, |A i j x| ≤ M) (hGb : ∀ i x, |G i x| ≤ C)
    (hAA : ∀ i j x, x ∈ Set.Icc l r → A i j x = A₀ i j x)
    (hGg : ∀ i x, x ∈ Set.Icc l r → G i x = g i x)
    (D : Set (ℝ × ℝ)) (hD : IsCompact D)
    (hDsub : ∀ z ∈ D, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc l r)
    (hDchar : ∀ z ∈ D, ∀ i s, s ∈ Set.Icc 0 z.1 → (s,flow a p i (s-z.1) z.2) ∈ D)
    (U : Field) (hU : ∀ i, Continuous (U i))
    (hU0 : ∀ i x, (0,x) ∈ D → U i (0,x) = g i x)
    (hUpde : ∀ z ∈ D, ∀ i, DifferentiableAt ℝ (U i) z ∧
        fderiv ℝ (U i) z (1,velo a p i z.2) = row A₀ U i z) :
    ∀ i z, z ∈ D → U i z = series a p A G i z := by
  set S := series a p A G with hSdef
  have hSc : ∀ i, Continuous (S i) := series_cont a p A G M C hM hC hA hG hAb hGb
  set W : Field := fun i z => U i z - S i z with hWdef
  have hWc : ∀ i, Continuous (W i) := fun i => (hU i).sub (hSc i)
  obtain ⟨E0, hE0⟩ := hD.exists_bound_of_continuousOn
    (f := fun z => |W 0 z| + |W 1 z|) (by
      have := hWc 0; have := hWc 1
      exact (by fun_prop : Continuous (fun z => |W 0 z| + |W 1 z|)).continuousOn)
  set E := max E0 0
  have hE : 0 ≤ E := le_max_right _ _
  have hEb : ∀ z ∈ D, ∀ i, |W i z| ≤ E := by
    intro z hz i
    have h1 := hE0 z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h2 : |W i z| ≤ |W 0 z| + |W 1 z| := by
      fin_cases i
      · simp
      · simp
    exact h2.trans (h1.trans (le_max_left _ _))
  have hint : ∀ z ∈ D, ∀ i, W i z = ∫ s in (0:ℝ)..z.1, row A W i (s, flow a p i (s - z.1) z.2) := by
    rintro ⟨t, x⟩ hz i
    obtain ⟨ht, hx⟩ := hDsub _ hz
    simp only at ht hx ⊢
    set ξ := flow a p i (-t) x with hξ
    have hfl : ∀ s, flow a p i s ξ = flow a p i (s - t) x := by
      intro s; rw [hξ, flow_add, sub_eq_add_neg]
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => W i (s, flow a p i s ξ))
        (row A W i (s, flow a p i s ξ)) s := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hpt : (s, flow a p i s ξ) ∈ D := by
        rw [hfl]; exact hDchar _ hz i s hs
      have hγ : HasDerivAt (fun s => ((s, flow a p i s ξ) : ℝ × ℝ))
          (1, velo a p i (flow a p i s ξ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_flow a p i ξ s)
      have hUd := ((hUpde _ hpt i).1.hasFDerivAt).comp_hasDerivAt s hγ
      rw [(hUpde _ hpt i).2] at hUd
      have hSd := series_char a p A G M C hM hC hA hG hAb hGb i ξ s
      have := hUd.sub hSd
      refine this.congr_deriv ?_
      have hin := (hDsub _ hpt).2
      simp only at hin
      unfold row
      rw [← hAA i 0 _ hin, ← hAA i 1 _ hin]
      simp only [hWdef]
      ring
    have hcont : Continuous (fun s => row A W i (s, flow a p i s ξ)) := by
      apply row_cont A W hA hWc i
      exact Continuous.prodMk continuous_id
        ((continuous_flow a p i).comp (by fun_prop : Continuous
          (fun s : ℝ => ((s, ξ) : ℝ × ℝ))))
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 t)
    have h0 : W i (0, flow a p i 0 ξ) = 0 := by
      rw [flow_zero]
      have hD0 : ((0:ℝ), ξ) ∈ D := by
        have := hDchar _ hz i 0 ⟨le_refl _, ht⟩
        simpa [hξ] using this
      have hξI := (hDsub _ hD0).2
      simp only [hWdef, hSdef]
      rw [hU0 i ξ hD0, series_zero, hGg i ξ hξI, sub_self]
    have hxt : flow a p i t ξ = x := by rw [hfl, sub_self, flow_zero]
    rw [h0, sub_zero, hxt] at hF
    rw [← hF]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [hfl]
  have hind : ∀ n, ∀ z ∈ D, ∀ i, |W i z| ≤ (2*M*|z.1|)^n / n ! * E := by
    intro n
    induction n with
    | zero => intro z hz i; simpa using hEb z hz i
    | succ n ih =>
      rintro ⟨t, x⟩ hz i
      obtain ⟨ht, hx⟩ := hDsub _ hz
      simp only at ht hx ⊢
      rw [hint _ hz i]
      have := int_pow_bound (fun s => row A W i (s, flow a p i (s - t) x))
        (E * (2*M)^(n+1) / n !) (by positivity) n t (by
          intro s hs
          rw [Set.uIoc_of_le ht] at hs
          have hpt := hDchar _ hz i s ⟨hs.1.le, hs.2⟩
          refine (row_bound A _ M hAb i _).trans ?_
          have h0 := ih _ hpt 0
          have h1 := ih _ hpt 1
          simp only at h0 h1
          calc M * (|W 0 (s, flow a p i (s - t) x)| + |W 1 (s, flow a p i (s - t) x)|)
              ≤ M * ((2*M*|s|)^n / n ! * E + (2*M*|s|)^n / n ! * E) := by gcongr
            _ = E * (2*M)^(n+1) / n ! * |s|^n := by rw [mul_pow]; ring)
      refine this.trans (le_of_eq ?_)
      rw [Nat.factorial_succ]; push_cast
      field_simp
      ring
  intro i z hz
  have hlim := ((Real.summable_pow_div_factorial (2*M*|z.1|)).tendsto_atTop_zero).mul_const E
  rw [zero_mul] at hlim
  have h0 : |W i z| ≤ 0 := ge_of_tendsto' hlim (fun n => hind n z hz i)
  have : W i z = 0 := abs_nonpos_iff.mp h0
  simp only [hWdef] at this
  linarith


end OMA.S_mo_254378

theorem OMA.solution : type_of% @OMA.S_mo_254378.main := by
  open OMA.S_mo_254378 in
  intro a p l r b c d e g hlr hden hg A₀ A G S
  have hA₀on : ∀ i j, ContinuousOn (A₀ i j) (Set.Icc l r) := by
    intro i j
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => hden i j x hx)
  have hA : ∀ i j, Continuous (A i j) := fun i j => (clip_cont_bdd hlr _ (hA₀on i j)).1
  have hG : ∀ i, Continuous (G i) := fun i => (clip_cont_bdd hlr _ (hg i)).1
  obtain ⟨M, hM, hAb⟩ := uniform_bound (fun i j x => A i j x)
    (fun i j => (clip_cont_bdd hlr _ (hA₀on i j)).2)
  obtain ⟨C, hC, hGb'⟩ := uniform_bound (κ := Unit) (fun i (_ : Unit) x => G i x)
    (fun i _ => (clip_cont_bdd hlr _ (hg i)).2)
  have hGb : ∀ i x, |G i x| ≤ C := fun i x => hGb' i () x
  have hAA : ∀ i j x, x ∈ Set.Icc l r → A i j x = A₀ i j x := by
    intro i j x hx; simp only [A]; rw [clip_eq hx]
  have hGg : ∀ i x, x ∈ Set.Icc l r → G i x = g i x := by
    intro i x hx; simp only [G]; rw [clip_eq hx]
  have hrow : ∀ (U : Field) i t x, x ∈ Set.Icc l r → row A U i (t,x) = row A₀ U i (t,x) := by
    intro U i t x hx; unfold row; simp only; rw [hAA i 0 x hx, hAA i 1 x hx]
  refine ⟨⟨2*M, C, by positivity, hC, fun n i t x => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs]; exact term_bound a p A G M C hM hC hAb hGb n i t x
  · exact fun i z => term_summable a p A G M C hM hC hAb hGb i z
  · exact series_cont a p A G M C hM hC hA hG hAb hGb
  · exact series_zero a p A G
  · exact series_char a p A G M C hM hC hA hG hAb hGb
  · intro i t x hx hd
    rw [series_pde a p A G M C hM hC hA hG hAb hGb i t x hd, hrow _ i t x hx]
  · intro D hD hDsub hDchar U hU hU0 hUpde
    exact series_uniq a p l r A A₀ G g M C hM hC hA hG hAb hGb hAA hGg D hD hDsub hDchar
      U hU hU0 hUpde
  · intro σ ξ v hξ hvel B V
    have hBon : ∀ i j, ContinuousOn (fun y => (A₀ i j y - (if i=j then σ else 0)) / velo a p i y)
        (Set.Icc l r) := by
      intro i j
      refine ContinuousOn.div ((hA₀on i j).sub continuousOn_const) ?_ (fun x hx => hvel i x hx)
      unfold velo; split_ifs <;> fun_prop
    have hB : ∀ i j, Continuous (B i j) := by
      intro i j
      have := (clip_cont_bdd hlr _ (hBon i j)).1
      exact this.comp (continuous_const.add continuous_id)
    obtain ⟨MB, hMB, hBb⟩ := uniform_bound (fun i j s => B i j s)
      (fun i j => by
        obtain ⟨K, hK⟩ := (clip_cont_bdd hlr _ (hBon i j)).2
        exact ⟨K, fun s => hK (ξ+s)⟩)
    have hms := fun i => mode_series B v hB MB hMB hBb i
    refine ⟨fun i x => (hms i).1 _, fun i => ?_, fun i t x hx => ?_⟩
    · simp only [V, sub_self, mul_zero, Real.exp_zero, one_mul]
      rw [tsum_eq_single 0]
      · rfl
      · intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        show ∫ s in (0:ℝ)..0, _ = 0
        simp
    · set w : I → ℝ → ℝ := fun j y => ∑' n, modeTerm B v n j y with hw
      have hwd := (hms i).2 (x - ξ)
      have hg2 : HasDerivAt (fun y : ℝ => w i (y - ξ))
          (B i 0 (x-ξ) * w 0 (x-ξ) + B i 1 (x-ξ) * w 1 (x-ξ)) x := by
        have := hwd.comp x ((hasDerivAt_id x).sub_const ξ)
        rw [mul_one] at this
        exact this
      have hf1 : HasDerivAt (fun t : ℝ => Real.exp (σ*t)) (Real.exp (σ*t) * σ) t := by
        have := ((hasDerivAt_id t).const_mul σ).exp
        simpa using this
      have hF := (HasDerivAt.comp_hasFDerivAt_of_eq (f := Prod.fst) (t,x) hf1 (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t,x))) rfl).mul
        (HasDerivAt.comp_hasFDerivAt_of_eq (f := Prod.snd) (t,x) hg2 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t,x))) rfl)
      have hV : V i = fun z : ℝ × ℝ => Real.exp (σ*z.1) * w i (z.2 - ξ) := rfl
      rw [hV]
      have hF' : HasFDerivAt (fun z : ℝ × ℝ => Real.exp (σ*z.1) * w i (z.2 - ξ))
          (Real.exp (σ*t) • ((B i 0 (x-ξ) * w 0 (x-ξ) + B i 1 (x-ξ) * w 1 (x-ξ)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) +
            w i (x - ξ) • ((Real.exp (σ*t) * σ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (t,x) := hF
      refine ⟨hF'.differentiableAt, ?_⟩
      rw [hF'.fderiv]
      have hvx := hvel i x hx
      have hBx : ∀ j, B i j (x-ξ) = (A₀ i j x - (if i=j then σ else 0)) / velo a p i x := by
        intro j; simp only [B]; rw [add_sub_cancel, clip_eq hx]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      rw [hBx 0, hBx 1]
      unfold row
      have hV2 : ∀ j, V j (t,x) = Real.exp (σ*t) * w j (x - ξ) := fun j => rfl
      rw [hV2 0, hV2 1]
      clear hF hF' hg2 hwd hV
      fin_cases i
      all_goals
        simp at hvx ⊢
        generalize w 0 (x-ξ) = w0
        generalize w 1 (x-ξ) = w1
        generalize Real.exp (σ*t) = E
        generalize velo a p _ x = vv at hvx ⊢
        field_simp
        ring
