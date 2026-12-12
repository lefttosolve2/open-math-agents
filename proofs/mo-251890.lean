import OMAStatements.S_mo_251890

open OMA.S_mo_251890
open Set Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace PlotComparison

private noncomputable def bump (c : ℝ) : ContDiffBump c where
  rIn := 1/2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def testBump (c : ℝ) : Tests :=
  ⟨bump c, (bump c).contDiff, (bump c).hasCompactSupport, by simp⟩

private theorem bump_value (c : ℝ) : testBump c c = 1 :=
  (bump c).eventuallyEq_one.eq_of_nhds

private noncomputable def tol (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then ((Encodable.encode h.choose : ℝ) + 1)⁻¹ else 1

private theorem tol_rat (q : ℚ) : tol q = ((Encodable.encode q : ℝ) + 1)⁻¹ := by
  unfold tol
  have h : ∃ p : ℚ, (p : ℝ) = q := ⟨q, rfl⟩
  rw [dif_pos h]
  rw [show h.choose = q from Rat.cast_injective h.choose_spec]

private theorem tol_scale (N : ℕ) :
    Dense {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ N ≤ Encodable.encode q} := by
  let bad : Set ℚ := {q | Encodable.encode q < N}
  have hbad : bad.Finite :=
    ((Finset.range N).finite_toSet.preimage (Encodable.encode_injective (α := ℚ)).injOn).subset
      (fun q hq => Finset.mem_range.mpr hq)
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  apply (hd.sdiff_finite (hbad.image ((↑) : ℚ → ℝ))).mono
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  refine ⟨q, rfl, le_of_not_gt ?_⟩
  exact fun hlt => hq ⟨q, hlt, rfl⟩

private theorem dense_tol_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| < tol x) : f = 0 := by
  ext x
  by_contra hn
  have hp : 0 < |f x| := abs_pos.mpr hn
  obtain ⟨N,hN⟩ := exists_nat_gt (|f x|⁻¹)
  have hc : IsClosed {y | |f y| ≤ ((N : ℝ) + 1)⁻¹} :=
    isClosed_le hf.abs continuous_const
  have hx : |f x| ≤ ((N : ℝ) + 1)⁻¹ :=
    closure_minimal (s := {y : ℝ | ∃ q : ℚ, (q : ℝ) = y ∧ N ≤ Encodable.encode q}) (by
      rintro _ ⟨q, rfl, hq⟩
      exact (hb q).le.trans (by
        rw [tol_rat]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hq))) hc (tol_scale N x)
  have hlt : ((N : ℝ) + 1)⁻¹ < |f x| :=
    (inv_lt_comm₀ (by positivity) hp).mpr (by linarith)
  exact hlt.not_ge hx

private theorem literal_discrete : strong False = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro U _
  have hopen (g : Tests) : @IsOpen Tests (strong False) {g} := by
    have hB : Basic g (fun _ _ => 0) tol = {g} := by
      ext f
      constructor
      · intro hf
        have he := dense_tol_zero (f.continuous.sub g.continuous)
          (fun x => hf x [] List.nodup_nil)
        exact mem_singleton_iff.mpr (TestFunction.ext (fun x => sub_eq_zero.mp (congrFun he x)))
      · intro he x l _
        have hfg : f = g := he
        subst f
        have hzero : (fun y : ℝ => g y - g y) = 0 := by ext; simp
        rw [hzero]
        have hact : act (fun _ _ => 0) l (0 : ℝ → ℝ) x = 0 := by cases l <;> simp [act]
        rw [hact, abs_zero]
        unfold tol
        split <;> positivity
    rw [← hB]
    apply isOpen_generateFrom_of_mem
    refine ⟨g, fun _ _ => 0, tol, fun _ => contDiff_const, ?_, ?_, False.elim, rfl⟩
    · intro x
      refine ⟨univ, univ_mem, ?_⟩
      simp
    · intro x
      unfold tol
      split <;> positivity
  have h : (⋃ g ∈ U, ({g} : Set Tests)) = U := by ext; simp
  rw [← h]
  exact @isOpen_biUnion Tests _ (strong False) U (fun g => ({g} : Set Tests)) (fun g _ => hopen g)

private def t0 : Time := ⟨0, le_rfl, zero_le_one⟩

private theorem nondiscrete_plot : plot ≠ ⊥ := by
  intro h
  let p : Time → Tests := fun t => (t : ℝ) • testBump 0
  have hp : IsPlot p := by
    refine ⟨⟨fun z : ℝ × ℝ => z.1 * testBump 0 z.2, ?_, ?_⟩,
      tsupport (testBump 0 : ℝ → ℝ), (testBump 0).hasCompactSupport, ?_⟩
    · exact (contDiff_fst.mul ((testBump 0).contDiff.comp contDiff_snd)).contDiffOn
    · intro t x
      rfl
    · intro t x hx
      have hz := image_eq_zero_of_notMem_tsupport hx
      change (t : ℝ) * testBump 0 x = 0 * testBump 0 x
      rw [hz, mul_zero, mul_zero]
  have ho : @IsOpen Tests plot {0} := by rw [h]; trivial
  have hs : p ⁻¹' {0} = {t0} := by
    ext t
    constructor
    · intro ht
      have hh : p t = 0 := ht
      have ht0 := congrArg (fun f : Tests => f 0) hh
      change (t : ℝ) * testBump 0 0 = 0 at ht0
      rw [bump_value, mul_one] at ht0
      exact mem_singleton_iff.mpr (Subtype.ext ht0)
    · rintro rfl
      simp [p, t0]
  have hp' := ho p hp
  rw [hs] at hp'
  obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.mp hp'
  have hV₀ : (0 : ℝ) ∈ V := by
    have : t0 ∈ ({t0} : Set Time) := mem_singleton _
    rw [← hV'] at this
    exact this
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV 0 hV₀
  let s : ℝ := min (ε/2) (1/2)
  have hs₀ : 0 < s := lt_min (by linarith) (by norm_num)
  let t : Time := ⟨s, hs₀.le, (min_le_right _ _).trans (by norm_num)⟩
  have ht : (t : ℝ) ∈ V := by
    apply hsub
    change dist s 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₀]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hm : t ∈ ({t0} : Set Time) := by rw [← hV']; exact ht
  have he := congrArg Subtype.val (mem_singleton_iff.mp hm)
  exact hs₀.ne' he

private theorem act_congr {X : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (l : List ℕ) (h : f =ᶠ[𝓝 x] g) : act X l f =ᶠ[𝓝 x] act X l g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact (EventuallyEq.rfl : X i =ᶠ[𝓝 x] X i).mul ih.deriv

private theorem act_zero (X : ℕ → ℝ → ℝ) (l : List ℕ) :
    act X l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    change X i x * deriv (act X l 0) x = 0
    rw [ih, deriv_zero, Pi.zero_apply, mul_zero]

private theorem act_missing {X : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    {i : ℕ} {l : List ℕ} (hi : i ∈ l) (hx : x ∉ tsupport (X i)) :
    act X l f =ᶠ[𝓝 x] 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hj
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change X i y * deriv (act X l f) y = 0
      rw [hy, Pi.zero_apply, zero_mul]
    · have h := (ih hj).deriv
      filter_upwards [h] with y hy
      change X j y * deriv (act X l f) y = 0
      rw [hy, deriv_zero, Pi.zero_apply, mul_zero]

private def strip : Set (ℝ × ℝ) := Icc 0 1 ×ˢ univ

private theorem strip_unique : UniqueDiffOn ℝ strip :=
  uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ

private noncomputable def partialX (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ F strip z (0, 1)

private theorem partial_smooth {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F strip) :
    ContDiffOn ℝ ∞ (partialX F) strip := by
  have h := (contDiffOn_infty_iff_fderivWithin strip_unique).mp hF
  exact h.2.clm_apply contDiffOn_const

private theorem partial_slice {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F strip)
    (t : Time) (x : ℝ) : deriv (fun y => F ((t : ℝ), y)) x = partialX F (t, x) := by
  have h := (hF.differentiableOn (by simp)) (t, x) ⟨t.2, mem_univ x⟩
  have hlin : HasDerivAt (fun y : ℝ => ((t : ℝ), y)) (0, 1) x := by
    simpa using (hasDerivAt_const x (t : ℝ)).prodMk (hasDerivAt_id x)
  have hmaps : MapsTo (fun y : ℝ => ((t : ℝ), y)) univ strip :=
    fun y _ => ⟨t.2, mem_univ y⟩
  exact ((h.hasFDerivWithinAt.comp_hasDerivWithinAt x hlin.hasDerivWithinAt hmaps).hasDerivAt
    (Filter.univ_mem)).deriv

private theorem joint_word {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F strip)
    {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i)) (l : List ℕ) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G strip ∧
      ∀ (t : Time) (x : ℝ), act X l (fun y => F ((t : ℝ), y)) x = G (t, x) := by
  induction l with
  | nil => exact ⟨F, hF, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨G,hG, he⟩ := ih
    refine ⟨fun z => X i z.2 * partialX G z, ((hX i).comp contDiff_snd).contDiffOn.mul
      (partial_smooth hG), ?_⟩
    intro t x
    change X i x * deriv (act X l (fun y => F ((t : ℝ), y))) x = _
    rw [show act X l (fun y => F ((t : ℝ), y)) = fun y => G (t, y) from funext (he t)]
    rw [partial_slice hG t]

private theorem finite_words (s : Finset ℕ) :
    {l : List ℕ | l.Nodup ∧ ∀ i ∈ l, i ∈ s}.Finite := by
  classical
  apply ((List.finite_length_le {i // i ∈ s} s.card).image
    (List.map (fun i : {i // i ∈ s} => i.val))).subset
  rintro l ⟨hnd, hmem⟩
  have hcard : l.length ≤ s.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun i hi => hmem i (List.mem_toFinset.mp hi))
  refine ⟨l.pmap (fun i hi => ⟨i, hi⟩) hmem, ?_, ?_⟩
  · simpa using hcard
  · simp [List.map_pmap]

private theorem relevance {X : ℕ → ℝ → ℝ} (hX : LocallyFinite (fun i => tsupport (X i)))
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ s : Finset ℕ, ∀ l : List ℕ, ∀ x ∈ K, (∃ i ∈ l, i ∉ s) →
      ∀ f : ℝ → ℝ, act X l f x = 0 := by
  classical
  let hs := hX.finite_nonempty_inter_compact hK
  refine ⟨hs.toFinset, ?_⟩
  rintro l x hx ⟨i, hi, his⟩ f
  have hi' : x ∉ tsupport (X i) := fun hit =>
    his (hs.mem_toFinset.mpr ⟨x, hit, hx⟩)
  exact (act_missing (f := f) hi hi').eq_of_nhds

private theorem joint_word_cont {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F strip)
    {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i)) (l : List ℕ) :
    Continuous (fun z : Time × ℝ => act X l (fun y => F ((z.1 : ℝ), y)) z.2) := by
  obtain ⟨G, hG, he⟩ := joint_word hF hX l
  simp_rw [he]
  exact continuousOn_univ.mp (hG.continuousOn.comp
    (f := fun z : Time × ℝ => ((z.1 : ℝ), z.2))
    (by fun_prop) (fun z _ => ⟨z.1.2, mem_univ z.2⟩))

private theorem plot_le_strong : plot ≤ strong True := by
  apply le_generateFrom_iff_subset_isOpen.2
  rintro _ ⟨g, X, ε, hX, hloc, hε, hec, rfl⟩
  intro p hp
  obtain ⟨⟨F,hF,hFp⟩, K, hK, hpK⟩ := hp
  obtain ⟨s, hs⟩ := relevance hloc hK
  let L : Set (List ℕ) := {l | l.Nodup ∧ ∀ i ∈ l, i ∈ s}
  have hL : L.Finite := finite_words s
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have hw (l : List ℕ) : Continuous (fun z : Time × ℝ =>
      act X l (fun y => p z.1 y - g y) z.2) := by
    have h := joint_word_cont (F := fun z => F z - g z.2)
      ((show ContDiffOn ℝ ∞ F strip from hF).sub (g.contDiff.comp contDiff_snd).contDiffOn)
      hX l
    simpa only [hFp] using h
  have hl (l : List ℕ) (hl : l ∈ L) : ∀ᶠ t' in 𝓝 t, ∀ x ∈ K,
      |act X l (fun y => p t' y - g y) x| < ε x := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    exact ((hw l).abs.continuousAt.eventually_lt
      ((hec trivial).comp continuous_snd).continuousAt (ht y l hl.1))
  have hall := hL.eventually_all.2 hl
  filter_upwards [hall] with t' ht'
  intro x l hnd
  by_cases hx : x ∈ K
  · by_cases hl : ∀ i ∈ l, i ∈ s
    · exact ht' l ⟨hnd,hl⟩ x hx
    · rw [hs l x hx (by push Not at hl; exact hl)]
      rw [abs_zero]
      exact hε x
  · have hh : (fun y => p t' y - g y) =ᶠ[𝓝 x] (fun y => p t y - g y) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hpK t' y hy, hpK t y hy]
    rw [(act_congr l hh).eq_of_nhds]
    exact ht x l hnd

private theorem act_ones (n : ℕ) (f : ℝ → ℝ) :
    act (fun _ _ => 1) (List.replicate n 0) f = iteratedDeriv n f := by
  induction n with
  | zero => exact iteratedDeriv_zero.symm
  | succ n ih =>
    rw [List.replicate_succ]
    change (fun x => 1 * deriv (act (fun _ _ => 1) (List.replicate n 0) f) x) = _
    simp only [ih, one_mul, iteratedDeriv_succ]

private theorem plot_jet {p : Time → Tests} (hp : IsPlot p) (n : ℕ) :
    Continuous (fun z : Time × ℝ => iteratedDeriv n (p z.1 : ℝ → ℝ) z.2) := by
  obtain ⟨⟨F,hF,he⟩, -⟩ := hp
  have h := joint_word_cont hF (fun _ => contDiff_const (c := (1 : ℝ))) (List.replicate n 0)
  simp only [act_ones, he] at h
  exact h

private def row (n : ℕ) : Set Tests :=
  {f | iteratedDeriv n (f : ℝ → ℝ) 0 = 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ f (n + 3)}

private def obstacle : Set Tests := ⋃ n, row n

private theorem row_plot_closed {p : Time → Tests} (hp : IsPlot p) (n : ℕ) :
    IsClosed (p ⁻¹' row n) := by
  have hval (x : ℝ) : Continuous (fun t : Time => p t x) := by
    simpa only [iteratedDeriv_zero, Function.comp_def] using (plot_jet hp 0).comp
      (by fun_prop : Continuous (fun t : Time => (t, x)))
  have hd : Continuous (fun t : Time => iteratedDeriv n (p t : ℝ → ℝ) 0) :=
    (plot_jet hp n).comp (by fun_prop : Continuous (fun t : Time => (t, (0 : ℝ))))
  have he : p ⁻¹' row n = {t : Time | iteratedDeriv n (p t : ℝ → ℝ) 0 = 1} ∩
      ⋂ x ∈ Icc (-1 : ℝ) 1, {t : Time | |p t x| ≤ p t (n + 3)} := by
    ext t
    simp [row]
  rw [he]
  exact (isClosed_eq hd continuous_const).inter (isClosed_iInter (fun x =>
    isClosed_iInter (fun _ => isClosed_le (hval x).abs (hval (n + 3)))))

private theorem no_row_without_marker {f : Tests} {n : ℕ} (hf : f ∈ row n) :
    f (n + 3) ≠ 0 := by
  intro hm
  have he : (f : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with x hx
    have hh := hf.2 x hx
    rw [hm] at hh
    exact abs_nonpos_iff.mp hh
  have hh := hf.1
  rw [he.iteratedDeriv_eq n] at hh
  simp at hh

private theorem obstacle_plot_closed {p : Time → Tests} (hp : IsPlot p) :
    IsClosed (p ⁻¹' obstacle) := by
  obtain ⟨K, hK, hpK⟩ := hp.2
  let K' := K ∪ tsupport (p t0 : ℝ → ℝ)
  have hK' : IsCompact K' := hK.union (p t0).hasCompactSupport
  obtain ⟨B,hB⟩ := hK'.bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt B
  have he : p ⁻¹' obstacle = ⋃ n ∈ (Finset.range N : Set ℕ), p ⁻¹' row n := by
    ext t
    simp only [obstacle, mem_preimage, mem_iUnion, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨n, ?_, hn⟩
      by_contra! hle
      have hnot : (n : ℝ) + 3 ∉ K' := fun h =>
        (show B < (n : ℝ) + 3 by linarith [show (N : ℝ) ≤ n by exact_mod_cast hle]).not_ge (hB h)
      have hh := (not_or.mp hnot : (n : ℝ) + 3 ∉ K ∧ (n : ℝ) + 3 ∉ tsupport (p t0 : ℝ → ℝ))
      exact no_row_without_marker hn
        ((hpK t (n+3) hh.1).trans (image_eq_zero_of_notMem_tsupport hh.2))
    · rintro ⟨n,_,hn⟩
      exact ⟨n,hn⟩
  rw [he]
  exact (Finset.range N).finite_toSet.isClosed_biUnion (fun n _ => row_plot_closed hp n)

private theorem plot_open_complement : @IsOpen Tests plot obstacleᶜ := by
  intro p hp
  rw [preimage_compl]
  exact (obstacle_plot_closed hp).isOpen_compl

private theorem zero_not_obstacle : (0 : Tests) ∉ obstacle := by
  intro hz
  obtain ⟨n,hn⟩ := mem_iUnion.mp hz
  exact no_row_without_marker hn (by rfl)

private theorem compact_from_interval {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∉ Icc a b, f x = 0) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal
    (fun x hx => by_contra (fun hn => (Function.mem_support.mp hx) (h x hn))) isClosed_Icc)

private noncomputable def β (x : ℝ) : ℝ := Real.exp x * bump 0 x

private theorem β_smooth : ContDiff ℝ ∞ β :=
  Real.contDiff_exp.mul (bump 0).contDiff

private theorem β_eq_exp : β =ᶠ[𝓝 (0 : ℝ)] Real.exp := by
  filter_upwards [(bump (0 : ℝ)).eventuallyEq_one] with x hx
  change Real.exp x * bump 0 x = Real.exp x
  rw [hx, Pi.one_apply, mul_one]

private theorem β_vanish {x : ℝ} (h : 1 ≤ |x|) : β x = 0 := by
  have hb := (bump (0 : ℝ)).zero_of_le_dist (by simpa [bump, Real.dist_eq] using h : (bump (0 : ℝ)).rOut ≤ dist x 0)
  simp [β, hb]

private theorem β_bound (x : ℝ) : |β x| ≤ Real.exp 1 := by
  by_cases hx : 1 ≤ |x|
  · rw [β_vanish hx, abs_zero]; positivity
  · calc
      |β x| = Real.exp x * bump 0 x :=
        abs_of_nonneg (mul_nonneg (Real.exp_pos x).le (bump 0).nonneg)
      _ ≤ Real.exp x := mul_le_of_le_one_right (Real.exp_pos x).le (bump 0).le_one
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self x).trans (le_of_not_ge hx))

private theorem β_at_zero (n : ℕ) : iteratedDeriv n β 0 = 1 := by
  rw [β_eq_exp.iteratedDeriv_eq n]
  have h := congrFun (iteratedDeriv_exp_const_mul n 1) 0
  simpa using h

private noncomputable def rate (k : ℕ) : ℝ := 2 ^ k

private theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

private theorem rate_one (k : ℕ) : 1 ≤ rate k := by unfold rate; exact one_le_pow₀ (by norm_num)

private noncomputable def core (n k : ℕ) (x : ℝ) : ℝ :=
  (rate k ^ n)⁻¹ * β (rate k * x)

private theorem core_smooth (n k : ℕ) : ContDiff ℝ ∞ (core n k) :=
  contDiff_const.mul (β_smooth.comp (contDiff_const.mul contDiff_id))

private theorem core_vanish {n k : ℕ} {x : ℝ} (h : 1 ≤ |x|) : core n k x = 0 := by
  unfold core
  rw [β_vanish, mul_zero]
  rw [abs_mul, abs_of_pos (rate_pos k)]
  exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (rate_one k))

private noncomputable def coreTest (n k : ℕ) : Tests :=
  ⟨core n k, core_smooth n k, compact_from_interval (a := -1) (b := 1) (fun x hx =>
    core_vanish (le_of_not_ge (fun h => hx (abs_le.mp h)))), by simp⟩

private noncomputable def marker (n : ℕ) : ℝ := n + 3

private noncomputable def witness (n k : ℕ) : Tests :=
  coreTest n k + ((rate k ^ n)⁻¹ * Real.exp 1) • testBump (marker n)

private theorem core_deriv (n k m : ℕ) (x : ℝ) :
    iteratedDeriv m (core n k) x =
      (rate k ^ n)⁻¹ * rate k ^ m * iteratedDeriv m β (rate k * x) := by
  unfold core
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (β_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (m : ℕ∞ω) ≤ ∞))]
  ring

private theorem marker_outside (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    testBump (marker n) x = 0 := by
  apply (bump (marker n)).zero_of_le_dist
  change 1 ≤ dist x (marker n)
  rw [Real.dist_eq, abs_of_nonpos (by unfold marker; linarith)]
  unfold marker
  linarith

private theorem witness_mem_row (n k : ℕ) : witness n k ∈ row n := by
  have he : (witness n k : ℝ → ℝ) =ᶠ[𝓝 0] core n k := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change core n k x + ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) x = _
    rw [marker_outside n hx.le, mul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rw [he.iteratedDeriv_eq n, core_deriv, mul_zero, β_at_zero, mul_one,
      inv_mul_cancel₀ (pow_ne_zero _ (rate_pos k).ne')]
  · intro x hx
    change |core n k x + ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) x| ≤
      core n k (marker n) + ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) (marker n)
    rw [marker_outside n hx.2, bump_value, mul_zero, add_zero, mul_one,
      core_vanish (n := n) (k := k) (x := marker n)
        (by unfold marker; rw [abs_of_nonneg (by positivity)]; linarith), zero_add]
    unfold core
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (rate_pos k) _))]
    exact mul_le_mul_of_nonneg_left (β_bound _) (inv_nonneg.mpr (pow_nonneg (rate_pos k).le _))

private theorem nat_smooth (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private theorem nat_lt_smooth (m : ℕ) : (m : ℕ∞ω) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)

private theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private noncomputable def coefficients (X : ℕ → ℝ → ℝ) : List ℕ → List (ℕ × (ℝ → ℝ))
  | [] => [(0, fun _ => 1)]
  | i :: l => (coefficients X l).flatMap fun p =>
      [(p.1, fun x => X i x * deriv p.2 x), (p.1 + 1, fun x => X i x * p.2 x)]

private noncomputable def evalCoefficients (P : List (ℕ × (ℝ → ℝ))) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (P.map (fun p => p.2 x * iteratedDeriv p.1 f x)).sum

private theorem coefficients_valid {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    (l : List ℕ) : ∀ p ∈ coefficients X l, p.1 ≤ l.length ∧ ContDiff ℝ ∞ p.2 := by
  induction l with
  | nil => simp [coefficients, contDiff_const]
  | cons i l ih =>
    intro p hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨hm, hs⟩ := ih q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl
    · exact ⟨hm.trans (Nat.le_succ _), (hX i).mul (smooth_deriv hs)⟩
    · exact ⟨Nat.succ_le_succ hm, (hX i).mul hs⟩

private theorem eval_step (Y : ℝ → ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (P : List (ℕ × (ℝ → ℝ))) (hP : ∀ p ∈ P, ContDiff ℝ ∞ p.2) (x : ℝ) :
    Y x * deriv (evalCoefficients P f) x =
      evalCoefficients (P.flatMap fun p =>
        [(p.1, fun y => Y y * deriv p.2 y), (p.1 + 1, fun y => Y y * p.2 y)]) f x := by
  induction P with
  | nil => change Y x * deriv (fun _ : ℝ => (0 : ℝ)) x = 0; simp
  | cons p P ih =>
    have hp := hP p (List.mem_cons_self)
    have hrest := fun q hq => hP q (List.mem_cons_of_mem p hq)
    have hD (q : ℕ × (ℝ → ℝ)) (hq : ContDiff ℝ ∞ q.2) :
        Differentiable ℝ (fun y => q.2 y * iteratedDeriv q.1 f y) :=
      (hq.differentiable (by decide)).mul (hf.differentiable_iteratedDeriv _ (nat_lt_smooth _))
    have hDP (Q : List (ℕ × (ℝ → ℝ))) (hQ : ∀ q ∈ Q, ContDiff ℝ ∞ q.2) :
        Differentiable ℝ (evalCoefficients Q f) := by
      induction Q with
      | nil => exact differentiable_const (c := (0 : ℝ))
      | cons q Q ihQ =>
        exact (hD q (hQ _ List.mem_cons_self)).add
          (ihQ (fun r hr => hQ r (List.mem_cons_of_mem q hr)))
    change Y x * deriv ((fun y => p.2 y * iteratedDeriv p.1 f y) + evalCoefficients P f) x = _
    rw [deriv_add (hD p hp x) (hDP P hrest x),
      deriv_fun_mul (hp.differentiable (by decide) x) (hf.differentiable_iteratedDeriv _ (nat_lt_smooth _) x),
      ← iteratedDeriv_succ, mul_add, ih hrest]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, evalCoefficients,
      List.map_cons, List.sum_cons]
    ring

private theorem act_expr {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (l : List ℕ) :
    act X l f = evalCoefficients (coefficients X l) f := by
  induction l with
  | nil => funext x; simp [act, evalCoefficients, coefficients]
  | cons i l ih =>
    funext x
    change X i x * deriv (act X l f) x = _
    rw [ih, eval_step (X i) hf _ (fun p hp => (coefficients_valid hX l p hp).2)]
    rfl

private theorem act_sub {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (l : List ℕ) (x : ℝ) :
    act X l (fun y => f y - g y) x = act X l f x - act X l g x := by
  rw [act_expr hX (hf.sub hg), act_expr hX hf, act_expr hX hg]
  unfold evalCoefficients
  induction coefficients X l with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := iteratedDeriv_sub (n := p.1) (x := x) (hf.contDiffAt.of_le (nat_smooth _))
      (hg.contDiffAt.of_le (nat_smooth _))
    change iteratedDeriv p.1 (fun y => f y - g y) x = _ at h
    rw [h, ih]
    ring

private theorem iter_compact {f : ℝ → ℝ} (h : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv

private theorem jet_bound {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (m : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv m f x| ≤ B :=
  by simpa only [Real.norm_eq_abs] using
    (hs.continuous_iteratedDeriv m (nat_smooth m)).bounded_above_of_compact_support (iter_compact hc m)

private theorem rate_decay (j : ℕ) (hj : 0 < j) :
    Tendsto (fun k : ℕ => (rate k ^ j)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have hbase : ((2 : ℝ) ^ j)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hj.ne')
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ ((2 : ℝ) ^ j)⁻¹) hbase
  convert h using 1
  funext k
  simp_rw [rate, ← inv_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private def SmallOn (K : Set ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x ∈ K, |f k x| < δ

private theorem small_add {K : Set ℝ} {f g : ℕ → ℝ → ℝ} (hf : SmallOn K f)
    (hg : SmallOn K g) : SmallOn K (fun k x => f k x + g k x) := by
  intro δ hδ
  filter_upwards [hf (δ/2) (by linarith), hg (δ/2) (by linarith)] with k hfk hgk x hx
  exact (abs_add_le _ _).trans_lt (by linarith [hfk x hx, hgk x hx])

private theorem from_decay {K : Set ℝ} {U : ℕ → ℝ → ℝ} {j : ℕ} (hj : 0 < j) (B : ℝ)
    (hU : ∀ k x, x ∈ K → |U k x| ≤ (rate k ^ j)⁻¹ * B) : SmallOn K U := by
  intro δ hδ
  have h := (rate_decay j hj).mul_const B
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const hδ] with k hk x hx
  exact (hU k x hx).trans_lt hk

private theorem core_small {n m : ℕ} (hm : m < n) (K : Set ℝ) :
    SmallOn K (fun k => iteratedDeriv m (core n k)) := by
  have hβ : HasCompactSupport β := (bump (0 : ℝ)).hasCompactSupport.mul_left
  obtain ⟨B,hB⟩ := jet_bound β_smooth hβ m
  apply from_decay (j := n - m) (by omega) B
  intro k x _
  have he : (rate k ^ n)⁻¹ * rate k ^ m = (rate k ^ (n - m))⁻¹ := by
    have hpow : rate k ^ n = rate k ^ (n - m) * rate k ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm.le]
    rw [hpow]; field_simp [(rate_pos k).ne']
  rw [core_deriv, he, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (rate_pos k) _))]
  exact mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr (pow_nonneg (rate_pos k).le _))

private theorem marker_small {n : ℕ} (hn : 0 < n) (m : ℕ) (K : Set ℝ) :
    SmallOn K (fun k => iteratedDeriv m (fun x =>
      ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) x)) := by
  obtain ⟨B,hB⟩ := jet_bound (testBump (marker n)).contDiff (testBump (marker n)).hasCompactSupport m
  apply from_decay hn (Real.exp 1 * B)
  intro k x _
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr (pow_pos (rate_pos k) _)) (Real.exp_pos _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le)
    (inv_nonneg.mpr (pow_nonneg (rate_pos k).le _))

private theorem witness_jet_add (n k m : ℕ) (x : ℝ) :
    iteratedDeriv m (witness n k : ℝ → ℝ) x = iteratedDeriv m (core n k) x +
      iteratedDeriv m (fun y => ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) y) x := by
  let B := ((rate k ^ n)⁻¹ * Real.exp 1)
  change iteratedDeriv m (core n k + fun y => B * testBump (marker n) y) x = _
  exact iteratedDeriv_add ((core_smooth n k).contDiffAt.of_le (nat_smooth m))
    ((contDiff_const.mul (testBump (marker n)).contDiff).contDiffAt.of_le (nat_smooth m))

private theorem witness_small_near {n m : ℕ} (hm : m < n) (K : Set ℝ) :
    SmallOn K (fun k => iteratedDeriv m (witness n k : ℝ → ℝ)) := by
  intro δ hδ
  filter_upwards [small_add (core_small hm K) (marker_small (by omega : 0 < n) m K) δ hδ]
    with k hk x hx
  rw [witness_jet_add]
  exact hk x hx

private theorem witness_small_far {n : ℕ} (hn : 0 < n) (m : ℕ) {K : Set ℝ}
    (hK : ∀ x ∈ K, 1 < x) : SmallOn K (fun k => iteratedDeriv m (witness n k : ℝ → ℝ)) := by
  intro δ hδ
  filter_upwards [marker_small hn m K δ hδ] with k hk x hx
  have hzero : core n k =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioi_mem_nhds (hK x hx)] with y hy
    exact core_vanish (hy.le.trans (le_abs_self y))
  rw [witness_jet_add, hzero.iteratedDeriv_eq m, iteratedDeriv_const_zero, zero_add]
  exact hk x hx

private theorem eval_small {K : Set ℝ} (hK : IsCompact K) {f : ℕ → ℝ → ℝ}
    (P : List (ℕ × (ℝ → ℝ))) (hP : ∀ p ∈ P, Continuous p.2 ∧
      SmallOn K (fun k => iteratedDeriv p.1 (f k))) :
    SmallOn K (fun k => evalCoefficients P (f k)) := by
  induction P with
  | nil =>
    intro δ hδ
    exact Eventually.of_forall (fun k x hx => by simpa [evalCoefficients] using hδ)
  | cons p P ih =>
    refine small_add ?_ (ih fun q hq => hP q (List.mem_cons_of_mem p hq))
    obtain ⟨hc,hj⟩ := hP p List.mem_cons_self
    obtain ⟨B,hB⟩ := (hK.image hc.abs).bddAbove
    let C : ℝ := max B 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    intro δ hδ
    filter_upwards [hj (δ/C) (div_pos hδ hC)] with k hk x hx
    rw [abs_mul]
    have hxB : |p.2 x| ≤ C := (hB ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hxB (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (hk x hx) hC).trans_le ((mul_div_cancel₀ δ hC.ne').le))

private theorem word_small {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    {K : Set ℝ} (hK : IsCompact K) {f : ℕ → ℝ → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) (l : List ℕ)
    (hs : ∀ m ≤ l.length, SmallOn K (fun k => iteratedDeriv m (f k))) :
    SmallOn K (fun k => act X l (f k)) := by
  simp_rw [act_expr hX (hf _)]
  apply eval_small hK
  intro p hp
  obtain ⟨hm, hc⟩ := coefficients_valid hX l p hp
  exact ⟨hc.continuous, hs _ hm⟩

private theorem act_cont {X : ℕ → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (l : List ℕ) : ContDiff ℝ ∞ (act X l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (hX i).mul (smooth_deriv ih)

private theorem witness_germ_zero (n k : ℕ) {x : ℝ}
    (hx : x ∉ Icc (-1 : ℝ) 1 ∪ Metric.closedBall (marker n) 1) :
    (witness n k : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
  have hclosed : IsClosed (Icc (-1 : ℝ) 1 ∪ Metric.closedBall (marker n) 1) :=
    isClosed_Icc.union Metric.isClosed_closedBall
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
  have h₀ : y ∉ Icc (-1 : ℝ) 1 := fun h => hy (Or.inl h)
  have h₁ : y ∉ Metric.closedBall (marker n) 1 := fun h => hy (Or.inr h)
  change core n k y + ((rate k ^ n)⁻¹ * Real.exp 1) * testBump (marker n) y = 0
  have hz : testBump (marker n) y = 0 :=
    (bump (marker n)).zero_of_le_dist (le_of_not_ge h₁)
  rw [core_vanish (le_of_not_ge (fun h => h₀ (abs_le.mp h))), hz, mul_zero, add_zero]

private theorem basic_approached (g : Tests) (X : ℕ → ℝ → ℝ) (ε : ℝ → ℝ)
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hloc : LocallyFinite (fun i => tsupport (X i)))
    (hε : ∀ x, 0 < ε x) (hec : Continuous ε) (hB : 0 ∈ Basic g X ε) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ᶠ k in (atTop : Filter ℕ), witness n k ∈ Basic g X ε := by
  classical
  let K₀ : Set ℝ := Icc (-1) 1
  obtain ⟨s₀, hs₀⟩ := relevance hloc (K := K₀) isCompact_Icc
  filter_upwards [eventually_gt_atTop s₀.card] with n hn
  let K₁ : Set ℝ := Metric.closedBall (marker n) 1
  let K := K₀ ∪ K₁
  have hK₁ : IsCompact K₁ := isCompact_closedBall _ _
  have hK : IsCompact K := isCompact_Icc.union hK₁
  have hnear : K₀.Nonempty := ⟨0, by norm_num [K₀]⟩
  obtain ⟨s, hs⟩ := relevance hloc hK
  let L : Set (List ℕ) := {l | l.Nodup ∧ ∀ i ∈ l, i ∈ s}
  have hL : L.Finite := finite_words s
  have hword (l : List ℕ) (hl : l ∈ L) :
      ∀ᶠ k in atTop, ∀ x ∈ K, |act X l (fun y => witness n k y - g y) x| < ε x := by
    let margin : ℝ → ℝ := fun x => ε x - |act X l (fun y => 0 - g y) x|
    have hmcont : Continuous margin :=
      hec.sub (act_cont hX (contDiff_const.sub g.contDiff) l).continuous.abs
    obtain ⟨x₀,hx₀,hmin⟩ := hK.exists_isMinOn (hnear.mono subset_union_left) hmcont.continuousOn
    have hd : 0 < margin x₀ := sub_pos.mpr (hB x₀ l hl.1)
    have hfar : ∀ x ∈ K₁, 1 < x := by
      intro x hx
      have hh : dist x (marker n) ≤ 1 := hx
      rw [Real.dist_eq, abs_le] at hh
      unfold marker at hh
      linarith [hh.1, Nat.cast_nonneg (α := ℝ) n]
    have hfar_small : SmallOn K₁ (fun k => act X l (witness n k : ℝ → ℝ)) :=
      word_small hX hK₁ (fun k => (witness n k).contDiff) l
        (fun m _ => witness_small_far (by omega) m hfar)
    have hnear_small : SmallOn K₀ (fun k => act X l (witness n k : ℝ → ℝ)) := by
      by_cases hgood : ∀ i ∈ l, i ∈ s₀
      · have hlength : l.length ≤ s₀.card := by
          rw [← List.toFinset_card_of_nodup hl.1]
          exact Finset.card_le_card (fun i hi => hgood i (List.mem_toFinset.mp hi))
        exact word_small hX isCompact_Icc (fun k => (witness n k).contDiff) l
          (fun m hm => witness_small_near (by omega) K₀)
      · intro δ hδ
        apply Eventually.of_forall
        intro k x hx
        change |act X l (witness n k : ℝ → ℝ) x| < δ
        rw [hs₀ l x hx (by push Not at hgood; exact hgood), abs_zero]
        exact hδ
    filter_upwards [hnear_small (margin x₀) hd, hfar_small (margin x₀) hd] with k hk₀ hk₁ x hx
    have hsmall := hx.elim (hk₀ x) (hk₁ x)
    rw [act_sub hX (witness n k).contDiff g.contDiff]
    have hconst : act X l (fun y => 0 - g y) x = -act X l (g : ℝ → ℝ) x := by
      change act X l (fun y => (0 : ℝ → ℝ) y - g y) x = _
      rw [act_sub hX (f := 0) contDiff_const g.contDiff, act_zero, Pi.zero_apply, zero_sub]
    have hmargin : margin x₀ ≤ margin x := hmin hx
    calc
      |act X l (witness n k : ℝ → ℝ) x - act X l (g : ℝ → ℝ) x| ≤
          |act X l (witness n k : ℝ → ℝ) x| + |act X l (g : ℝ → ℝ) x| := abs_sub _ _
      _ < ε x := by dsimp [margin] at hmargin; rw [hconst, abs_neg] at hmargin; linarith
  filter_upwards [hL.eventually_all.2 hword] with k hk x l hnd
  by_cases hx : x ∈ K
  · by_cases hl : ∀ i ∈ l, i ∈ s
    · exact hk l ⟨hnd,hl⟩ x hx
    · rw [hs l x hx (by push Not at hl; exact hl), abs_zero]
      exact hε x
  · have he := (witness_germ_zero n k hx).sub
      (EventuallyEq.rfl : (g : ℝ → ℝ) =ᶠ[𝓝 x] (g : ℝ → ℝ))
    change |act X l ((witness n k : ℝ → ℝ) - (g : ℝ → ℝ)) x| < ε x
    rw [(act_congr l he).eq_of_nhds]
    exact hB x l hnd

private theorem complement_not_strong : ¬ @IsOpen Tests (strong True) obstacleᶜ := by
  intro ho
  have hlim : Tendsto (fun p : ℕ × ℕ => witness p.1 p.2) (atTop.curry atTop)
      (@nhds Tests (strong True) 0) := by
    apply tendsto_nhds_generateFrom_iff.mpr
    rintro _ ⟨g,X,ε,hX,hloc,hε,hec,rfl⟩ hB
    exact eventually_curry_iff.mpr (basic_approached g X ε hX hloc hε (hec trivial) hB)
  have hclose : obstacleᶜ ∈ @nhds Tests (strong True) 0 :=
    @IsOpen.mem_nhds Tests (strong True) 0 obstacleᶜ ho zero_not_obstacle
  have hmem : ∀ᶠ p : ℕ × ℕ in atTop.curry atTop, witness p.1 p.2 ∈ obstacleᶜ := hlim hclose
  obtain ⟨n, hn⟩ := (eventually_curry_iff.mp hmem).exists
  obtain ⟨k, hk⟩ := hn.exists
  exact hk (mem_iUnion.mpr ⟨n, witness_mem_row n k⟩)

theorem comparison : strong False = ⊥ ∧ plot ≠ ⊥ ∧ plot < strong True := by
  refine ⟨literal_discrete, nondiscrete_plot, lt_of_le_not_ge plot_le_strong ?_⟩
  intro h
  exact complement_not_strong (h _ plot_open_complement)


end PlotComparison

theorem OMA.solution : type_of% @OMA.S_mo_251890.main := PlotComparison.comparison
