import OMAStatements.S_arxiv_2501_05437

namespace OMA.X_arxiv_2501_05437
open Filter Topology Set

noncomputable def gc (f : ℝ → ℝ) (ν c : ℝ) (t : ℝ) : ℝ := f t + c * t ^ (1 - ν) / (ν - 1)

theorem hasDeriv_gc (f f' : ℝ → ℝ) (ν c t : ℝ) (hν : 1 < ν) (ht : 0 < t)
    (hf : HasDerivAt f (f' t) t) :
    HasDerivAt (gc f ν c) (t ^ (-ν) * (t ^ ν * f' t - c)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - ν)) ((1 - ν) * t ^ (1 - ν - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 := hf.add ((h1.const_mul c).div_const (ν - 1))
  show HasDerivAt (fun x => f x + c * x ^ (1 - ν) / (ν - 1)) _ t
  refine h2.congr_deriv ?_
  have hν1 : ν - 1 ≠ 0 := by linarith
  have e : 1 - ν - 1 = -ν := by ring
  rw [e]
  have hm : t ^ (-ν) * t ^ ν = 1 := by
    rw [← Real.rpow_add ht]; simp
  field_simp
  linear_combination (-(f' t * (ν - 1))) * hm

theorem anti (f f' : ℝ → ℝ) (ν c T : ℝ) (hν : 1 < ν) (hT : 0 < T)
    (hder : ∀ t ≥ T, HasDerivAt f (f' t) t) (hle : ∀ t ≥ T, t ^ ν * f' t ≤ c) :
    AntitoneOn (gc f ν c) (Ici T) := by
  have hD : ∀ t ∈ Ici T, HasDerivAt (gc f ν c) (t ^ (-ν) * (t ^ ν * f' t - c)) t :=
    fun t ht => hasDeriv_gc f f' ν c t hν (lt_of_lt_of_le hT ht) (hder t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
  · intro t ht; exact (hD t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hD t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans hT ht
    have := hle t (le_of_lt ht)
    apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0.le _)
    linarith

theorem mono (f f' : ℝ → ℝ) (ν c T : ℝ) (hν : 1 < ν) (hT : 0 < T)
    (hder : ∀ t ≥ T, HasDerivAt f (f' t) t) (hge : ∀ t ≥ T, c ≤ t ^ ν * f' t) :
    MonotoneOn (gc f ν c) (Ici T) := by
  have hD : ∀ t ∈ Ici T, HasDerivAt (gc f ν c) (t ^ (-ν) * (t ^ ν * f' t - c)) t :=
    fun t ht => hasDeriv_gc f f' ν c t hν (lt_of_lt_of_le hT ht) (hder t ht)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
  · intro t ht; exact (hD t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hD t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans hT ht
    have := hge t (le_of_lt ht)
    apply mul_nonneg (Real.rpow_nonneg ht0.le _)
    linarith

theorem pow_lim (ν : ℝ) (hν : 1 < ν) : Tendsto (fun t : ℝ => t ^ (1 - ν)) atTop (𝓝 0) := by
  have := tendsto_rpow_neg_atTop (show 0 < ν - 1 by linarith)
  simpa [neg_sub] using this

theorem gc_lim (f : ℝ → ℝ) (ν c L : ℝ) (hν : 1 < ν) (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (gc f ν c) atTop (𝓝 L) := by
  have := hf.add (((pow_lim ν hν).const_mul c).div_const (ν - 1))
  show Tendsto (fun t => f t + c * t ^ (1 - ν) / (ν - 1)) atTop (𝓝 L)
  simpa using this

/-- For every ε > 0, eventually the comparison inequalities hold. -/
theorem window (f f' : ℝ → ℝ) (ν a ε : ℝ) (hε : 0 < ε)
    (hder : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hlim : Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a)) :
    ∃ T, 0 < T ∧ (∀ t ≥ T, HasDerivAt f (f' t) t) ∧ ∀ t ≥ T, a - ε ≤ t ^ ν * f' t ∧ t ^ ν * f' t ≤ a + ε := by
  have h2 : ∀ᶠ t in atTop, a - ε ≤ t ^ ν * f' t ∧ t ^ ν * f' t ≤ a + ε := by
    have := (Metric.tendsto_nhds.mp hlim) ε hε
    filter_upwards [this] with t ht
    rw [Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hder.and h2)
  refine ⟨max T 1, by positivity, fun t ht => (hT t (le_of_max_le_left ht)).1,
    fun t ht => (hT t (le_of_max_le_left ht)).2⟩

end OMA.X_arxiv_2501_05437

open Filter Topology Set OMA.X_arxiv_2501_05437 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hder hlim
  have hν1 : 0 < ν - 1 := by linarith
  -- existence of the limit
  obtain ⟨T, hT, hdT, hbT⟩ := window f f' ν a 1 one_pos hder hlim
  have hA := anti f f' ν (a + 1) T hν hT hdT (fun t ht => (hbT t ht).2)
  have hM := mono f f' ν (a - 1) T hν hT hdT (fun t ht => (hbT t ht).1)
  set G : ℝ → ℝ := fun t => gc f ν (a + 1) (max t T) with hG
  have hGanti : Antitone G := by
    intro x y hxy
    exact hA (show T ≤ max x T from le_max_right _ _) (show T ≤ max y T from le_max_right _ _)
      (max_le_max hxy le_rfl)
  have hGbdd : BddBelow (range G) := by
    refine ⟨gc f ν (a - 1) T, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hm : T ≤ max x T := le_max_right _ _
    have h1 : gc f ν (a - 1) T ≤ gc f ν (a - 1) (max x T) := hM (mem_Ici.mpr le_rfl) hm hm
    have h2 : gc f ν (a - 1) (max x T) ≤ gc f ν (a + 1) (max x T) := by
      unfold gc
      have : 0 ≤ (max x T) ^ (1 - ν) := Real.rpow_nonneg (by positivity) _
      have : (a - 1) * (max x T) ^ (1 - ν) / (ν - 1) ≤ (a + 1) * (max x T) ^ (1 - ν) / (ν - 1) := by
        apply div_le_div_of_nonneg_right _ hν1.le; nlinarith
      linarith
    exact h1.trans h2
  set L := ⨅ i, G i
  have hGlim : Tendsto G atTop (𝓝 L) := tendsto_atTop_ciInf hGanti hGbdd
  have hfL : Tendsto f atTop (𝓝 L) := by
    have h := hGlim.sub ((((pow_lim ν hν).const_mul (a + 1)).div_const (ν - 1)))
    simp only [mul_zero, zero_div, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    simp only [hG, gc, max_eq_left ht]
    ring
  refine ⟨L, hfL, ?_⟩
  -- the rate
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T', hT', hdT', hbT'⟩ := window f f' ν a (ε * (ν - 1) / 2) (by positivity) hder hlim
  set δ := ε * (ν - 1) / 2
  have hA' := anti f f' ν (a + δ) T' hν hT' hdT' (fun t ht => (hbT' t ht).2)
  have hM' := mono f f' ν (a - δ) T' hν hT' hdT' (fun t ht => (hbT' t ht).1)
  refine ⟨T', fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hT' ht
  -- upper: L ≤ gc (a+δ) t ; lower: gc (a-δ) t ≤ L
  have hup : L ≤ gc f ν (a + δ) t := by
    apply le_of_tendsto (gc_lim f ν (a + δ) L hν hfL)
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hA' (show T' ≤ t from ht) (show T' ≤ s from le_trans ht hs) hs
  have hlo : gc f ν (a - δ) t ≤ L := by
    apply ge_of_tendsto (gc_lim f ν (a - δ) L hν hfL)
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hM' (show T' ≤ t from ht) (show T' ≤ s from le_trans ht hs) hs
  unfold gc at hup hlo
  have hp : t ^ (ν - 1) * t ^ (1 - ν) = 1 := by
    rw [← Real.rpow_add ht0]; simp
  have hq : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos ht0 _
  set P := t ^ (ν - 1)
  set Q := t ^ (1 - ν)
  rw [Real.dist_eq, abs_lt]
  have e1 : P * (f t - L) - a / (1 - ν) = P * (f t - L) + a / (ν - 1) := by
    rw [show 1 - ν = -(ν - 1) by ring, div_neg]; ring
  rw [e1]
  have hν1' : ν - 1 ≠ 0 := hν1.ne'
  -- P * (f t - L) ≥ -(a+δ)/(ν-1) and ≤ -(a-δ)/(ν-1)
  have k1 : P * (f t - L) ≥ -(a + δ) / (ν - 1) := by
    have : f t - L ≥ -((a + δ) * Q / (ν - 1)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hq.le
    have : P * (-((a + δ) * Q / (ν - 1))) = -(a + δ) / (ν - 1) := by
      field_simp; linear_combination (-(a + δ)) * hp
    linarith
  have k2 : P * (f t - L) ≤ -(a - δ) / (ν - 1) := by
    have : f t - L ≤ -((a - δ) * Q / (ν - 1)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hq.le
    have : P * (-((a - δ) * Q / (ν - 1))) = -(a - δ) / (ν - 1) := by
      field_simp; linear_combination (-(a - δ)) * hp
    linarith
  have hδ : δ / (ν - 1) = ε / 2 := by simp only [δ]; field_simp
  constructor
  · have : -(a + δ) / (ν - 1) + a / (ν - 1) = -(δ / (ν - 1)) := by ring
    rw [hδ] at this
    linarith
  · have : -(a - δ) / (ν - 1) + a / (ν - 1) = δ / (ν - 1) := by ring
    rw [hδ] at this
    linarith
