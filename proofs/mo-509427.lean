import OMAStatements.S_mo_509427
import Mathlib

-- Problem: Holomorphic functions from the perspective of functional analysis
-- Statement: statements/mo-509427.lean (declaration OMA.S_mo_509427.main)
-- Credit: @mjkang-estrella

open Set Filter Topology MeasureTheory intervalIntegral

namespace OMA.S_mo_509427

theorem ftc_curve {V : Set ℂ} {g G : ℂ → ℂ} (hG : ∀ z ∈ V, HasDerivAt G (g z) z)
    (hg : ContinuousOn g V) {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγc : ContinuousOn γ (Icc a b)) (hγd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) (hmaps : MapsTo γ (Icc a b) V) :
    ∫ t in a..b, g (γ t) * γ' t = G (γ b) - G (γ a) := by
  have hGc : ContinuousOn G V := fun z hz => (hG z hz).continuousAt.continuousWithinAt
  apply integral_eq_sub_of_hasDerivAt_of_le (f := fun t => G (γ t)) hab
  · exact hGc.comp hγc hmaps
  · intro t ht
    exact (hG (γ t) (hmaps (Ioo_subset_Icc_self ht))).comp t (hγd t ht)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (hg.comp hγc hmaps).mul hγ'

theorem curve_facts {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt γ (derivWithin γ (Icc 0 1) t) t) ∧
    ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) := by
  refine ⟨hγ.continuousOn, fun t ht => ?_,
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl⟩
  have hd : DifferentiableWithinAt ℝ γ (Icc 0 1) t :=
    hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)
  have hn : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [derivWithin_of_mem_nhds hn]
  exact (hd.differentiableAt hn).hasDerivAt

theorem contourIntegral_deriv_eq_zero {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hmaps : MapsTo γ (Icc 0 1) U) (hcl : γ 0 = γ 1) : contourIntegral (deriv G) γ = 0 := by
  obtain ⟨h1, h2, h3⟩ := curve_facts hγ
  unfold contourIntegral
  rw [ftc_curve (G := G) (fun z hz => (hG.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
    (hG.deriv hU).continuousOn zero_le_one h1 h2 h3 hmaps, hcl, sub_self]

theorem contourIntegral_congr {U : Set ℂ} {h₁ h₂ : ℂ → ℂ} (h : EqOn h₁ h₂ U) {γ : ℝ → ℂ}
    (hmaps : MapsTo γ (Icc 0 1) U) : contourIntegral h₁ γ = contourIntegral h₂ γ := by
  unfold contourIntegral
  apply integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [h (hmaps ht)]

theorem contourIntegral_add {U : Set ℂ} {h₁ h₂ : ℂ → ℂ} (hc₁ : ContinuousOn h₁ U)
    (hc₂ : ContinuousOn h₂ U) {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hmaps : MapsTo γ (Icc 0 1) U) :
    contourIntegral (fun z => h₁ z + h₂ z) γ = contourIntegral h₁ γ + contourIntegral h₂ γ := by
  obtain ⟨h1, -, h3⟩ := curve_facts hγ
  unfold contourIntegral
  simp only [add_mul]
  apply intervalIntegral.integral_add
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hc₁.comp h1 hmaps).mul h3
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hc₂.comp h1 hmaps).mul h3

-- ## Segments

noncomputable def seg (a b : ℂ) (t : ℝ) : ℂ := a + (Real.smoothTransition t : ℂ) * (b - a)

theorem contDiff_ofReal_comp {g : ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun t => (g t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hg

theorem contDiff_theta (n : ℕ) : ContDiff ℝ n Real.smoothTransition := by
  exact Real.smoothTransition.contDiff (n := n)

theorem seg_contDiff (a b : ℂ) (n : ℕ) : ContDiff ℝ n (seg a b) := by
  unfold seg
  exact contDiff_const.add ((contDiff_ofReal_comp (contDiff_theta n)).mul contDiff_const)

theorem seg_mem_of_convex {s : Set ℂ} (hs : Convex ℝ s) {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s)
    (t : ℝ) : seg a b t ∈ s := by
  unfold seg
  have := hs.add_smul_sub_mem ha hb (t := Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  simpa [Complex.real_smul] using this

theorem seg_zero (a b : ℂ) : seg a b 0 = a := by simp [seg]

theorem seg_one (a b : ℂ) : seg a b 1 = b := by simp [seg]

/-- the integral of `f` along the smooth segment from `a` to `b` -/
noncomputable def E (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, f (seg a b t) * deriv (seg a b) t

theorem E_eq {f G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hG : ∀ z ∈ Metric.ball c r, HasDerivAt G (f z) z)
    (hf : ContinuousOn f (Metric.ball c r)) {a b : ℂ} (ha : a ∈ Metric.ball c r)
    (hb : b ∈ Metric.ball c r) : E f a b = G b - G a := by
  have hs := seg_contDiff a b 1
  unfold E
  rw [ftc_curve hG hf zero_le_one hs.continuous.continuousOn
    (fun t _ => ((hs.differentiable (by norm_num)) t).hasDerivAt)
    (hs.continuous_deriv le_rfl).continuousOn
    (fun t _ => seg_mem_of_convex (convex_ball c r) ha hb t), seg_zero, seg_one]

-- ## Chains of edges

def Edge (U : Set ℂ) (a b : ℂ) : Prop :=
  ∃ c r, Metric.ball c r ⊆ U ∧ a ∈ Metric.ball c r ∧ b ∈ Metric.ball c r

theorem Edge.symm {U : Set ℂ} {a b : ℂ} (h : Edge U a b) : Edge U b a := by
  obtain ⟨c, r, h1, h2, h3⟩ := h
  exact ⟨c, r, h1, h3, h2⟩

theorem E_edge {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {a b : ℂ}
    (h : Edge U a b) :
    ∃ c r G, Metric.ball c r ⊆ U ∧ a ∈ Metric.ball c r ∧ b ∈ Metric.ball c r ∧
      (∀ z ∈ Metric.ball c r, HasDerivAt G (f z) z) ∧ E f a b = G b - G a := by
  obtain ⟨c, r, hU, ha, hb⟩ := h
  obtain ⟨G, hG⟩ := (hf.mono hU).isExactOn_ball
  exact ⟨c, r, G, hU, ha, hb, hG, E_eq hG (hf.mono hU).continuousOn ha hb⟩

theorem E_swap {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {a b : ℂ}
    (h : Edge U a b) : E f b a = - E f a b := by
  obtain ⟨c, r, G, hU, ha, hb, hG, h1⟩ := E_edge hf h
  rw [E_eq hG (hf.mono hU).continuousOn hb ha, h1]
  ring

def IsChain (U : Set ℂ) (z : ℕ → ℂ) (N : ℕ) : Prop := ∀ i < N, Edge U (z i) (z (i + 1))

noncomputable def chainSum (f : ℂ → ℂ) (z : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, E f (z i) (z (i + 1))

noncomputable def loop (z : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  z 0 + ∑ i ∈ Finset.range N, (Real.smoothTransition (N * t - i) : ℂ) * (z (i + 1) - z i)

theorem loop_contDiff (z : ℕ → ℂ) (N k : ℕ) : ContDiff ℝ k (loop z N) := by
  unfold loop
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact (contDiff_ofReal_comp ((contDiff_theta k).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul contDiff_const

theorem loop_piece (z : ℕ → ℂ) {N i : ℕ} (hi : i < N) {t : ℝ} (ht1 : (i : ℝ) ≤ N * t)
    (ht2 : N * t ≤ i + 1) : loop z N t = seg (z i) (z (i + 1)) (N * t - i) := by
  unfold loop seg
  rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ N by omega), Finset.sum_range_succ]
  have h1 : ∑ j ∈ Finset.range i, (Real.smoothTransition (N * t - j) : ℂ) * (z (j + 1) - z j) = z i - z 0 := by
    rw [← Finset.sum_range_sub z i]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_range.1 hj)
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  have h2 : ∑ j ∈ Finset.Ico (i + 1) N, (Real.smoothTransition (N * t - j) : ℂ) * (z (j + 1) - z j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  rw [h1, h2]
  ring

theorem exists_piece {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i < N, (i : ℝ) ≤ N * t ∧ N * t ≤ i + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h0 : 0 ≤ ((M + 1 : ℕ) : ℝ) * t := mul_nonneg (by positivity) ht.1
  by_cases hfl : ⌊((M + 1 : ℕ) : ℝ) * t⌋₊ < M + 1
  · exact ⟨_, hfl, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
  · refine ⟨M, by omega, ?_, ?_⟩
    · have h1 : ((M + 1 : ℕ) : ℝ) ≤ ⌊((M + 1 : ℕ) : ℝ) * t⌋₊ := by exact_mod_cast not_lt.1 hfl
      have h2 := Nat.floor_le h0
      push_cast at h1 h2 ⊢
      linarith
    · have : ((M + 1 : ℕ) : ℝ) * t ≤ ((M + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      push_cast at this ⊢
      linarith

theorem loop_mapsTo {U : Set ℂ} {z : ℕ → ℂ} {N : ℕ} (hN : 0 < N) (hz : IsChain U z N) :
    MapsTo (loop z N) (Icc 0 1) U := by
  intro t ht
  obtain ⟨i, hi, h1, h2⟩ := exists_piece hN ht
  rw [loop_piece z hi h1 h2]
  obtain ⟨c, r, hB, ha, hb⟩ := hz i hi
  exact hB (seg_mem_of_convex (convex_ball c r) ha hb _)

theorem loop_zero (z : ℕ → ℂ) (N : ℕ) : loop z N 0 = z 0 := by
  unfold loop
  rw [Finset.sum_eq_zero]
  · simp
  intro i _
  rw [Real.smoothTransition.zero_of_nonpos (by simp)]
  simp

theorem loop_one (z : ℕ → ℂ) (N : ℕ) : loop z N 1 = z N := by
  unfold loop
  have : ∑ i ∈ Finset.range N, (Real.smoothTransition (N * 1 - i) : ℂ) * (z (i + 1) - z i) =
      ∑ i ∈ Finset.range N, (z (i + 1) - z i) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.1 hj)
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  rw [this, Finset.sum_range_sub]
  ring

theorem loop_integral {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℕ → ℂ}
    {N : ℕ} (hN : 0 < N) (hz : IsChain U z N) :
    contourIntegral f (loop z N) = chainSum f z N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := loop_contDiff z N 1
  have hd : ∀ t, HasDerivAt (loop z N) (deriv (loop z N) t) t :=
    fun t => ((hc.differentiable (by norm_num)) t).hasDerivAt
  have hdc : Continuous (deriv (loop z N)) := hc.continuous_deriv (by norm_num)
  have hmaps := loop_mapsTo hN hz
  have step1 : contourIntegral f (loop z N) =
      ∫ t in (0 : ℝ)..1, f (loop z N t) * deriv (loop z N) t := by
    unfold contourIntegral
    apply integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only
    rw [(hd t).differentiableAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  rw [step1]
  have hcont : ContinuousOn (fun t => f (loop z N t) * deriv (loop z N) t) (Icc 0 1) :=
    (hf.continuousOn.comp hc.continuous.continuousOn hmaps).mul hdc.continuousOn
  have hsub : ∀ k < N, uIcc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Icc 0 1 := by
    intro k hk
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
    rw [uIcc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) hNr.le)]
    apply Icc_subset_Icc
    · positivity
    · rw [div_le_one hNr]; exact hk'
  have hsplit := sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => f (loop z N t) * deriv (loop z N) t) (a := fun k : ℕ => (k : ℝ) / N) (n := N)
    (fun k hk => (hcont.mono (hsub k hk)).intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at hsplit
  rw [← hsplit]
  unfold chainSum
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  obtain ⟨c, r, G, hB, ha, hb, hG, hE⟩ := E_edge hf (hz i hi')
  have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hNr.le
  have hpiece : MapsTo (loop z N) (Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) (Metric.ball c r) := by
    intro t ht
    have h1 : (i : ℝ) ≤ N * t := by
      have := mul_le_mul_of_nonneg_left ht.1 hNr.le
      rwa [mul_div_cancel₀ _ hNr.ne'] at this
    have h2 : N * t ≤ i + 1 := by
      have := mul_le_mul_of_nonneg_left ht.2 hNr.le
      rw [mul_div_cancel₀ _ hNr.ne'] at this
      push_cast at this
      exact this
    rw [loop_piece z hi' h1 h2]
    exact seg_mem_of_convex (convex_ball c r) ha hb _
  rw [hE, ftc_curve hG (hf.mono hB).continuousOn hle hc.continuous.continuousOn
    (fun t _ => hd t) hdc.continuousOn hpiece]
  have e1 : loop z N ((i : ℝ) / N) = z i := by
    rw [loop_piece z hi' (by rw [mul_div_cancel₀ _ hNr.ne']) (by rw [mul_div_cancel₀ _ hNr.ne']; linarith),
      mul_div_cancel₀ _ hNr.ne', sub_self, seg_zero]
  have e2 : loop z N (((i + 1 : ℕ) : ℝ) / N) = z (i + 1) := by
    rw [loop_piece z hi' (by rw [mul_div_cancel₀ _ hNr.ne']; push_cast; linarith)
      (by rw [mul_div_cancel₀ _ hNr.ne']; push_cast; linarith), mul_div_cancel₀ _ hNr.ne']
    push_cast
    rw [add_sub_cancel_left, seg_one]
  rw [e1, e2]

-- ## Chain algebra

def concat (z : ℕ → ℂ) (N : ℕ) (w : ℕ → ℂ) : ℕ → ℂ := fun i => if i ≤ N then z i else w (i - N)

theorem concat_left {z w : ℕ → ℂ} {N i : ℕ} (h : i ≤ N) : concat z N w i = z i := by
  simp [concat, h]

theorem concat_right {z w : ℕ → ℂ} {N : ℕ} (hzw : z N = w 0) (x : ℕ) :
    concat z N w (N + x) = w x := by
  unfold concat
  split_ifs with h
  · have : x = 0 := by omega
    subst this
    simpa using hzw
  · congr 1
    omega

theorem IsChain.concat {U : Set ℂ} {z w : ℕ → ℂ} {N M : ℕ} (hz : IsChain U z N)
    (hw : IsChain U w M) (hzw : z N = w 0) : IsChain U (concat z N w) (N + M) := by
  intro i hi
  by_cases h : i < N
  · rw [concat_left h.le, concat_left (by omega)]
    exact hz i h
  · obtain ⟨x, rfl⟩ : ∃ x, i = N + x := ⟨i - N, by omega⟩
    rw [concat_right hzw, show N + x + 1 = N + (x + 1) by ring, concat_right hzw]
    exact hw x (by omega)

theorem chainSum_concat {f : ℂ → ℂ} {z w : ℕ → ℂ} {N M : ℕ} (hzw : z N = w 0) :
    chainSum f (concat z N w) (N + M) = chainSum f z N + chainSum f w M := by
  unfold chainSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.1 hi
    rw [concat_left this.le, concat_left (by omega)]
  · apply Finset.sum_congr rfl
    intro x _
    rw [concat_right hzw, show N + x + 1 = N + (x + 1) by ring, concat_right hzw]

def rev (z : ℕ → ℂ) (N : ℕ) : ℕ → ℂ := fun i => z (N - i)

theorem IsChain.rev {U : Set ℂ} {z : ℕ → ℂ} {N : ℕ} (hz : IsChain U z N) :
    IsChain U (rev z N) N := by
  intro i hi
  unfold OMA.S_mo_509427.rev
  have := (hz (N - (i + 1)) (by omega)).symm
  rwa [show N - (i + 1) + 1 = N - i by omega] at this

theorem chainSum_rev {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℕ → ℂ} {N : ℕ}
    (hz : IsChain U z N) : chainSum f (rev z N) N = - chainSum f z N := by
  unfold chainSum
  rw [← Finset.sum_range_reflect (fun i => E f (z i) (z (i + 1))) N, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.1 hi
  unfold OMA.S_mo_509427.rev
  have he := hz (N - 1 - i) (by omega)
  rw [show N - 1 - i + 1 = N - i by omega] at he
  rw [show N - 1 - i + 1 = N - i by omega, show N - (i + 1) = N - 1 - i by omega]
  exact E_swap hf he

def single (a b : ℂ) : ℕ → ℂ := fun i => if i = 0 then a else b

theorem IsChain.single {U : Set ℂ} {a b : ℂ} (h : Edge U a b) : IsChain U (single a b) 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  simpa [OMA.S_mo_509427.single] using h

theorem chainSum_single (f : ℂ → ℂ) (a b : ℂ) : chainSum f (single a b) 1 = E f a b := by
  simp [chainSum, single]

theorem chainSum_closed {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hper : ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Icc 0 1)) → MapsTo γ (Icc 0 1) U →
      γ 0 = γ 1 → contourIntegral f γ = 0)
    {z : ℕ → ℂ} {N : ℕ} (hz : IsChain U z N) (hcl : z N = z 0) : chainSum f z N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [chainSum]
  rw [← loop_integral hf hN hz]
  exact hper _ (fun k => (loop_contDiff z N k).contDiffOn) (loop_mapsTo hN hz)
    (by rw [loop_zero, loop_one, hcl])

theorem chainSum_eq {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hper : ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Icc 0 1)) → MapsTo γ (Icc 0 1) U →
      γ 0 = γ 1 → contourIntegral f γ = 0)
    {z w : ℕ → ℂ} {N M : ℕ} (hz : IsChain U z N) (hw : IsChain U w M) (h0 : z 0 = w 0)
    (h1 : z N = w M) : chainSum f z N = chainSum f w M := by
  have hzw : z N = rev w M 0 := by simp [rev, h1]
  have hc := hz.concat hw.rev hzw
  have := chainSum_closed hf hper hc (by
    rw [concat_right hzw M, concat_left (Nat.zero_le N)]
    simp [rev, h0])
  rw [chainSum_concat hzw, chainSum_rev hf hw] at this
  linear_combination this

def rel (U : Set ℂ) (a b : ℂ) : Prop := ∃ z : ℕ → ℂ, ∃ N, IsChain U z N ∧ z 0 = a ∧ z N = b

def chainSetoid (U : Set ℂ) : Setoid ℂ where
  r := rel U
  iseqv := {
    refl := fun a => ⟨fun _ => a, 0, fun i hi => absurd hi (Nat.not_lt_zero _), rfl, rfl⟩
    symm := fun ⟨z, N, hz, h0, h1⟩ => ⟨rev z N, N, hz.rev, by simp [rev, h1], by simp [rev, h0]⟩
    trans := fun ⟨z, N, hz, h0, h1⟩ ⟨w, M, hw, h0', h1'⟩ =>
      ⟨concat z N w, N + M, hz.concat hw (h1.trans h0'.symm),
        by rw [concat_left (Nat.zero_le _), h0], by rw [concat_right (h1.trans h0'.symm), h1']⟩ }

noncomputable def rep (U : Set ℂ) (b : ℂ) : ℂ := (Quotient.mk (chainSetoid U) b).out

theorem rel_rep (U : Set ℂ) (b : ℂ) : rel U (rep U b) b :=
  Quotient.mk_out (s := chainSetoid U) b

theorem rep_eq {U : Set ℂ} {a b : ℂ} (h : rel U a b) : rep U a = rep U b := by
  unfold rep
  rw [Quotient.sound (s := chainSetoid U) h]

noncomputable def Fp (U : Set ℂ) (f : ℂ → ℂ) (b : ℂ) : ℂ :=
  chainSum f (rel_rep U b).choose (rel_rep U b).choose_spec.choose

theorem Fp_spec {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hper : ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Icc 0 1)) → MapsTo γ (Icc 0 1) U →
      γ 0 = γ 1 → contourIntegral f γ = 0)
    {b : ℂ} {z : ℕ → ℂ} {N : ℕ} (hz : IsChain U z N) (h0 : z 0 = rep U b) (h1 : z N = b) :
    Fp U f b = chainSum f z N := by
  obtain ⟨hc, hc0, hc1⟩ := (rel_rep U b).choose_spec.choose_spec
  exact chainSum_eq hf hper hc hz (hc0.trans h0.symm) (hc1.trans h1.symm)

theorem exists_primitive {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hper : ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Icc 0 1)) → MapsTo γ (Icc 0 1) U →
      γ 0 = γ 1 → contourIntegral f γ = 0) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  refine ⟨Fp U f, fun z0 hz0 => ?_⟩
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hU z0 hz0
  obtain ⟨G, hG⟩ := (hf.mono hB).isExactOn_ball
  have hz0B : z0 ∈ Metric.ball z0 r := Metric.mem_ball_self hr
  obtain ⟨hc, hc0, hc1⟩ := (rel_rep U z0).choose_spec.choose_spec
  have key : ∀ w ∈ Metric.ball z0 r, Fp U f w = Fp U f z0 + (G w - G z0) := by
    intro w hw
    have hedge : Edge U z0 w := ⟨z0, r, hB, hz0B, hw⟩
    have hrel : rel U z0 w := ⟨single z0 w, 1, IsChain.single hedge, rfl, rfl⟩
    have hrep : rep U z0 = rep U w := rep_eq hrel
    have hcs : (rel_rep U z0).choose (rel_rep U z0).choose_spec.choose = single z0 w 0 := by
      simp [single, hc1]
    rw [Fp_spec hf hper (hc.concat (IsChain.single hedge) hcs)
      (by rw [concat_left (Nat.zero_le _), hc0, hrep])
      (by rw [concat_right hcs 1]; simp [single]),
      chainSum_concat hcs, chainSum_single, E_eq hG (hf.mono hB).continuousOn hz0B hw]
    rfl
  have hev : Fp U f =ᶠ[𝓝 z0] fun w => Fp U f z0 + (G w - G z0) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z0 hr) key
  exact (((hG z0 hz0B).sub_const (G z0)).const_add (Fp U f z0)).congr_of_eventuallyEq hev

-- ## Polynomial weights and the induction

theorem differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

theorem degree_derivative_lt_of {q : Polynomial ℂ} {n : ℕ} (hq : q.degree < (n + 1 : ℕ)) :
    (Polynomial.derivative q).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero] at hq ⊢
  intro m hm
  rw [Polynomial.coeff_derivative, hq (m + 1) (by omega), zero_mul]

theorem exists_antideriv (p : Polynomial ℂ) {n : ℕ} (hp : p.degree < n) :
    ∃ q : Polynomial ℂ, Polynomial.derivative q = p ∧ q.degree < (n + 1 : ℕ) := by
  refine ⟨∑ i ∈ Finset.range n, Polynomial.C (p.coeff i / (i + 1)) * Polynomial.X ^ (i + 1),
    ?_, ?_⟩
  · ext m
    rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < n
    · rw [Finset.sum_eq_single m]
      · simp only [if_true]
        field_simp
      · intro b _ hb
        rw [if_neg (by omega)]
      · intro h
        exact absurd (Finset.mem_range.2 hm) h
    · rw [Polynomial.degree_lt_iff_coeff_zero] at hp
      rw [hp m (by omega), Finset.sum_eq_zero, zero_mul]
      intro b hb
      rw [if_neg (by have := Finset.mem_range.1 hb; omega)]
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.1 hb; omega)]

theorem period_parts {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hfg : ∀ z ∈ U, HasDerivAt f (g z) z) (hg : ContinuousOn g U) (q : Polynomial ℂ)
    {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hmaps : MapsTo γ (Icc 0 1) U)
    (hcl : γ 0 = γ 1) :
    contourIntegral (fun z => (Polynomial.derivative q).eval z * f z) γ +
      contourIntegral (fun z => q.eval z * g z) γ = 0 := by
  have hG : DifferentiableOn ℂ (fun z => q.eval z * f z) U :=
    q.differentiable.differentiableOn.mul hf
  have h0 := contourIntegral_deriv_eq_zero hU hG hγ hmaps hcl
  rw [contourIntegral_congr (h₁ := deriv fun z => q.eval z * f z)
      (h₂ := fun z => (Polynomial.derivative q).eval z * f z + q.eval z * g z)
      (fun z hz => by exact ((q.hasDerivAt z).mul (hfg z hz)).deriv) hmaps,
    contourIntegral_add (h₁ := fun z => (Polynomial.derivative q).eval z * f z)
      (h₂ := fun z => q.eval z * g z)
      (by exact (Polynomial.derivative q).continuous.continuousOn.mul hf.continuousOn)
      (by exact q.continuous.continuousOn.mul hg) hγ hmaps] at h0
  exact h0

theorem main_iff {U : Set ℂ} (hU : IsOpen U) (n : ℕ) : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
    ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn (iteratedDeriv n F) f U) ↔
      ∀ p : Polynomial ℂ, p.degree < n →
        ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
          Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
            contourIntegral (fun z => p.eval z * f z) γ = 0) := by
  induction n with
  | zero =>
    intro f hf
    constructor
    · intro _ p hp
      have : p = 0 := by
        ext m
        rw [Polynomial.degree_lt_iff_coeff_zero] at hp
        simpa using hp m (Nat.zero_le m)
      subst this
      intro γ _ _ _
      simp [contourIntegral]
    · intro _
      exact ⟨f, hf, fun z _ => by simp⟩
  | succ n ih =>
    intro g hg
    constructor
    · rintro ⟨F, hF, hFg⟩ q hq γ hγ hmaps hcl
      have hf : DifferentiableOn ℂ (iteratedDeriv n F) U := differentiableOn_iteratedDeriv hU hF n
      have hfg : ∀ z ∈ U, HasDerivAt (iteratedDeriv n F) (g z) z := by
        intro z hz
        have h1 := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
        have h2 : deriv (iteratedDeriv n F) z = g z := by
          rw [← iteratedDeriv_succ]
          exact hFg hz
        rwa [h2] at h1
      have h1 := (ih (iteratedDeriv n F) hf).1 ⟨F, hF, fun z _ => rfl⟩
        (Polynomial.derivative q) (degree_derivative_lt_of hq) γ hγ hmaps hcl
      have h2 := period_parts hU hf hfg hg.continuousOn q (hγ 1) hmaps hcl
      rw [h1, zero_add] at h2
      exact h2
    · intro hper
      obtain ⟨f, hfg⟩ := exists_primitive hU hg (fun γ hγ hmaps hcl => by
        have h1 : (1 : Polynomial ℂ).degree < (n + 1 : ℕ) := by
          rw [Polynomial.degree_one]
          exact_mod_cast Nat.succ_pos n
        simpa using hper 1 h1 γ hγ hmaps hcl)
      have hf : DifferentiableOn ℂ f U :=
        fun z hz => (hfg z hz).differentiableAt.differentiableWithinAt
      obtain ⟨F, hF, hFf⟩ := (ih f hf).2 (by
        intro p hp γ hγ hmaps hcl
        obtain ⟨q, hqd, hqdeg⟩ := exists_antideriv p hp
        have h2 := period_parts hU hf hfg hg.continuousOn q (hγ 1) hmaps hcl
        rw [hqd, hper q hqdeg γ hγ hmaps hcl, add_zero] at h2
        exact h2)
      refine ⟨F, hF, fun z hz => ?_⟩
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n F =ᶠ[𝓝 z] f := Filter.eventually_of_mem (hU.mem_nhds hz) hFf
      rw [hev.deriv_eq]
      exact (hfg z hz).deriv

-- ## Closedness of `L_n` in `C(U)`

noncomputable def extU (U : Set ℂ) (g : C(U, ℂ)) : ℂ → ℂ := by
  classical
  exact fun z => if h : z ∈ U then g ⟨z, h⟩ else 0

theorem extU_of_mem {U : Set ℂ} (g : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) : extU U g z = g ⟨z, hz⟩ :=
  by unfold extU; exact dif_pos hz

theorem extU_continuousOn {U : Set ℂ} (g : C(U, ℂ)) : ContinuousOn (extU U g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  funext x
  exact extU_of_mem g x.2

theorem mem_S_iff {U : Set ℂ} (hU : IsOpen U) (n : ℕ) (g : C(U, ℂ)) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ∀ z : U, iteratedDeriv n F z = g z) ↔
    (DifferentiableOn ℂ (extU U g) U ∧ ∀ p : Polynomial ℂ, p.degree < n →
      ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Icc 0 1)) → MapsTo γ (Icc 0 1) U → γ 0 = γ 1 →
        contourIntegral (fun z => p.eval z * extU U g z) γ = 0) := by
  have heq : ∀ F : ℂ → ℂ,
      (∀ z : U, iteratedDeriv n F z = g z) ↔ EqOn (iteratedDeriv n F) (extU U g) U := by
    intro F
    constructor
    · intro h z hz
      rw [extU_of_mem g hz]
      exact h ⟨z, hz⟩
    · intro h z
      rw [h z.2, extU_of_mem g z.2]
  constructor
  · rintro ⟨F, hF, hFg⟩
    have hd : DifferentiableOn ℂ (extU U g) U :=
      (differentiableOn_iteratedDeriv hU hF n).congr (fun z hz => ((heq F).1 hFg hz).symm)
    exact ⟨hd, (main_iff hU n _ hd).1 ⟨F, hF, (heq F).1 hFg⟩⟩
  · rintro ⟨hd, hper⟩
    obtain ⟨F, hF, hFg⟩ := (main_iff hU n _ hd).2 hper
    exact ⟨F, hF, (heq F).2 hFg⟩

theorem isClosed_S {U : Set ℂ} (hU : IsOpen U) (n : ℕ) :
    IsClosed {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
      ∀ z : U, iteratedDeriv n F z = g z} := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  apply IsSeqClosed.isClosed
  intro gs g hgs hlim
  simp only [Set.mem_ofPred_eq] at hgs ⊢
  simp only [mem_S_iff hU n] at hgs ⊢
  have hloc := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim
  have e1 : (fun i (x : U) => extU U (gs i) x) = fun i a => gs i a := by
    funext i x
    exact extU_of_mem _ x.2
  have e2 : extU U g ∘ (↑) = ⇑g := by
    funext x
    exact extU_of_mem _ x.2
  have hlocU : TendstoLocallyUniformlyOn (fun m => extU U (gs m)) (extU U g) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, e1, e2]
    exact hloc
  refine ⟨hlocU.differentiableOn (Filter.Eventually.of_forall fun m => (hgs m).1) hU, ?_⟩
  intro p hp γ hγ hmaps hcl
  obtain ⟨h1, -, h3⟩ := curve_facts (hγ 1)
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn h1
  have hunif : TendstoUniformlyOn (fun m => extU U (gs m)) (extU U g) atTop (γ '' Icc 0 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlocU _ (image_subset_iff.2 hmaps) hK
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => p.eval (γ t) * derivWithin γ (Icc 0 1) t)
    ((p.continuous.comp_continuousOn h1).mul h3)
  have hF : TendstoUniformlyOn
      (fun m t => (fun z => p.eval z * extU U (gs m) z) (γ t) * derivWithin γ (Icc 0 1) t)
      (fun t => (fun z => p.eval z * extU U g z) (γ t) * derivWithin γ (Icc 0 1) t)
      atTop (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hC' : 0 < max C 0 + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / (max C 0 + 1)) (by positivity)]
      with m hm
    intro t ht
    have k1 := hm (γ t) (mem_image_of_mem γ ht)
    have k2 := hC t ht
    rw [dist_eq_norm] at k1 ⊢
    have k3 : p.eval (γ t) * extU U g (γ t) * derivWithin γ (Icc 0 1) t -
        p.eval (γ t) * extU U (gs m) (γ t) * derivWithin γ (Icc 0 1) t =
        (p.eval (γ t) * derivWithin γ (Icc 0 1) t) * (extU U g (γ t) - extU U (gs m) (γ t)) := by
      ring
    rw [k3, norm_mul]
    have k4 : ‖p.eval (γ t) * derivWithin γ (Icc 0 1) t‖ *
        ‖extU U g (γ t) - extU U (gs m) (γ t)‖ ≤
        (max C 0 + 1) * ‖extU U g (γ t) - extU U (gs m) (γ t)‖ :=
      mul_le_mul_of_nonneg_right (k2.trans (by linarith [le_max_left C 0])) (norm_nonneg _)
    have k5 : (max C 0 + 1) * ‖extU U g (γ t) - extU U (gs m) (γ t)‖ <
        (max C 0 + 1) * (ε / (max C 0 + 1)) := mul_lt_mul_of_pos_left k1 hC'
    rw [mul_div_cancel₀ _ hC'.ne'] at k5
    linarith
  have hlimI := hF.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Filter.Eventually.of_forall fun m => by
      rw [uIcc_of_le zero_le_one]
      exact ((p.continuous.continuousOn.mul (extU_continuousOn (gs m))).comp h1 hmaps).mul h3)
  have hzero : (fun m => ∫ t in (0 : ℝ)..1,
      (fun z => p.eval z * extU U (gs m) z) (γ t) * derivWithin γ (Icc 0 1) t) = fun _ => 0 := by
    funext m
    exact (hgs m).2 p hp γ hγ hmaps hcl
  rw [hzero] at hlimI
  exact (tendsto_nhds_unique tendsto_const_nhds hlimI).symm

theorem main_proof :
    (∀ (U : Set ℂ), IsOpen U → ∀ (n : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f U →
      ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn (iteratedDeriv n F) f U) ↔
        ∀ p : Polynomial ℂ, p.degree < n →
          ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
            Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
              contourIntegral (fun z => p.eval z * f z) γ = 0)) ∧
    (∀ (U : Set ℂ), IsOpen U → ∀ n : ℕ,
      IsClosed {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z} ∧
      IsComplete {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z}) := by
  refine ⟨fun U hU n f hf => main_iff hU n f hf, fun U hU n => ⟨isClosed_S hU n, ?_⟩⟩
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  exact (isClosed_S hU n).isComplete

end OMA.S_mo_509427

theorem OMA.solution : type_of% @OMA.S_mo_509427.main := OMA.S_mo_509427.main_proof
