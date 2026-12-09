import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H2.R1 of step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R1.H2
-- Credit: @zainhash

/-!
The second moment of a short-window count differs from twice the
signed ramp sum by an affine function of the window width. Secants
recover the interior closed pair counts. A one-sided tent controls
the remaining window near spacing one.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1_H2_R1

open Filter MeasureTheory
open scoped Topology Classical
open MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

/- The finite support consists of the ordinates with nonzero analytic
order. Using this support retains multiplicities in both coordinates. -/
private theorem ordinate_mem {T γ : ℝ} :
    γ ∈ (finite_ordinate_support T).toFinset ↔
      γ ∈ Set.Ioc 0 T ∧ zetaCriticalZeroMultiplicity γ ≠ 0 := by
  simp

private theorem inner_count_eq_finite (T γ l u : ℝ) :
    Complex.zeroCountOn riemannZeta
      {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Set.Ioc 0 T ∧ l ≤ z.im - γ ∧ z.im - γ ≤ u} =
      ∑ η ∈ (finite_ordinate_support T).toFinset,
        if l ≤ η - γ ∧ η - γ ≤ u then zetaCriticalZeroMultiplicity η else 0 := by
  let e : ℝ ↪ ℂ :=
    ⟨fun η => (1 / 2 : ℂ) + Complex.I * (η : ℂ), fun _ _ eq =>
      by simpa using congrArg Complex.im eq⟩
  have eim (η : ℝ) : (e η).im = η := by simp [e]
  have ere (η : ℝ) : (e η).re = 1 / 2 := by simp [e]
  have ei {z : ℂ} (hz : z.re = 1 / 2) : e z.im = z := by
    apply Complex.ext
    · rw [ere, hz]
    · exact eim _
  have em (η : ℝ) :
      analyticOrderNatAt riemannZeta (e η) = zetaCriticalZeroMultiplicity η := by
    rw [zetaCriticalZeroMultiplicity, Complex.zeroCountOn_singleton]
    rfl
  let S := (finite_ordinate_support T).toFinset
  let region := {z : ℂ |
    z.re = 1 / 2 ∧ z.im ∈ Set.Ioc 0 T ∧ l ≤ z.im - γ ∧ z.im - γ ≤ u}
  let f := region.indicator (analyticOrderNatAt riemannZeta)
  have hsupport : Function.support f ⊆ ↑(S.map e) := by
    intro z hz
    have hne : f z ≠ 0 := hz
    have hreg : z ∈ region := by
      by_contra hn
      exact hne (Set.indicator_of_notMem hn _)
    have hord : analyticOrderNatAt riemannZeta z ≠ 0 := by
      simpa only [f, Set.indicator_of_mem hreg] using hne
    have hm : z.im ∈ S := by
      refine ordinate_mem.mpr ⟨hreg.2.1, ?_⟩
      rw [← em, ei hreg.1]
      exact hord
    exact Finset.mem_map.mpr ⟨z.im, hm, ei hreg.1⟩
  change (∑ᶠ z ∈ region, analyticOrderNatAt riemannZeta z) = _
  rw [finsum_mem_def, finsum_eq_finsetSum_of_support_subset f hsupport, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro η hη
  have hηT := (ordinate_mem.mp hη).1
  simp only [f, region, Set.indicator, Set.mem_ofPred, ere, eim, hηT, true_and, em]

private theorem zetaPairCorrelationCount_eq_double (T a b : ℝ) :
    let S := (finite_ordinate_support T).toFinset
    zetaPairCorrelationCount T a b =
      ∑ γ ∈ S, ∑ η ∈ S,
        if 2 * Real.pi * a / Real.log T ≤ η - γ ∧ η - γ ≤ 2 * Real.pi * b / Real.log T
        then zetaCriticalZeroMultiplicity γ * zetaCriticalZeroMultiplicity η else 0 := by
  dsimp only
  unfold zetaPairCorrelationCount
  simp_rw [inner_count_eq_finite]
  let S := (finite_ordinate_support T).toFinset
  let g (γ : ℝ) := zetaCriticalZeroMultiplicity γ * ∑ η ∈ S,
    if 2 * Real.pi * a / Real.log T ≤ η - γ ∧ η - γ ≤ 2 * Real.pi * b / Real.log T
    then zetaCriticalZeroMultiplicity η else 0
  have hs : Function.support ((Set.Ioc 0 T).indicator g) ⊆ ↑S := by
    intro γ hγ
    have hne : (Set.Ioc 0 T).indicator g γ ≠ 0 := hγ
    have hin : γ ∈ Set.Ioc 0 T := by
      by_contra hn
      exact hne (Set.indicator_of_notMem hn _)
    refine ordinate_mem.mpr ⟨hin, ?_⟩
    intro hm
    exact hne (by simp [g, hin, hm])
  change (∑ᶠ γ ∈ Set.Ioc 0 T, g γ) = _
  rw [finsum_mem_def, finsum_eq_finsetSum_of_support_subset _ hs]
  apply Finset.sum_congr rfl
  intro γ hγ
  rw [Set.indicator_of_mem (ordinate_mem.mp hγ).1]
  simp only [g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η hη
  split_ifs <;> simp

private theorem zetaPairCorrelationCount_eq_scaled {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    let S := (finite_ordinate_support T).toFinset
    (zetaPairCorrelationCount T a b : ℝ) / ((T / (2 * Real.pi)) * Real.log T) =
      ∑ p ∈ S.product S,
        (((zetaCriticalZeroMultiplicity p.1 : ℝ) * zetaCriticalZeroMultiplicity p.2) /
          ((T / (2 * Real.pi)) * Real.log T)) *
          (if a ≤ (p.2 - p.1) / (2 * Real.pi / Real.log T) ∧
              (p.2 - p.1) / (2 * Real.pi / Real.log T) ≤ b then 1 else 0) := by
  dsimp only
  have hscale : 0 < 2 * Real.pi / Real.log T :=
    div_pos (by positivity) (Real.log_pos hT)
  rw [zetaPairCorrelationCount_eq_double, Finset.product_eq_sprod, Finset.sum_product]
  simp only [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro γ hγ
  apply Finset.sum_congr rfl
  intro η hη
  have hc :
      (a ≤ (η - γ) / (2 * Real.pi / Real.log T) ∧
        (η - γ) / (2 * Real.pi / Real.log T) ≤ b) ↔
      (2 * Real.pi * a / Real.log T ≤ η - γ ∧ η - γ ≤ 2 * Real.pi * b / Real.log T) := by
    rw [le_div_iff₀ hscale, div_le_iff₀ hscale]
    rw [show a * (2 * Real.pi / Real.log T) = 2 * Real.pi * a / Real.log T by ring,
      show b * (2 * Real.pi / Real.log T) = 2 * Real.pi * b / Real.log T by ring]
  simp only [hc]
  split_ifs <;> simp

/- A pair contributes at either closed endpoint. The two slopes at each
end retain those contributions on the upper side of the squeeze. -/
private theorem atom_squeeze {a b h x : ℝ} (hh : 0 ≤ h) (hab : a + h ≤ b) :
    let D r := max (r + h - x) 0 - max (r - x) 0
    D (b - h) - D a ≤ (if a ≤ x ∧ x ≤ b then h else 0) ∧
      (if a ≤ x ∧ x ≤ b then h else 0) ≤ D b - D (a - h) := by
  let B r := min h (max (r + h - x) 0)
  have hB (r : ℝ) : max (r + h - x) 0 - max (r - x) 0 = B r := by
    dsimp [B]
    by_cases hx : x ≤ r
    · rw [max_eq_left (by linarith : 0 ≤ r + h - x),
        max_eq_left (sub_nonneg.mpr hx), min_eq_left (by linarith : h ≤ r + h - x)]
      ring
    · have hxr : r ≤ x := le_of_not_ge hx
      rw [max_eq_right (sub_nonpos.mpr hxr), sub_zero,
        min_eq_right (max_le (by linarith) hh)]
  have monoB : Monotone B := fun r s hrs =>
    min_le_min_left _ (max_le_max (by linarith) le_rfl)
  have bnonneg (r : ℝ) : 0 ≤ B r := le_min hh (le_max_right _ _)
  have ble (r : ℝ) : B r ≤ h := min_le_left _ _
  have bwidth {r : ℝ} (hx : x ≤ r) : B r = h :=
    min_eq_left ((show h ≤ r + h - x by linarith).trans (le_max_left _ _))
  have bzero {r : ℝ} (hx : r + h ≤ x) : B r = 0 := by
    unfold B
    rw [max_eq_right (sub_nonpos.mpr hx), min_eq_right hh]
  dsimp only
  simp only [hB]
  by_cases hx : a ≤ x ∧ x ≤ b
  · simp only [if_pos hx]
    exact ⟨by linarith [ble (b - h), bnonneg a],
      by rw [bwidth hx.2, bzero (r := a - h) (by linarith [hx.1]), sub_zero]⟩
  · simp only [if_neg hx]
    refine ⟨?_, sub_nonneg.mpr (monoB (by linarith))⟩
    by_cases hxa : x ≤ a
    · rw [bwidth (show x ≤ b - h by linarith), bwidth hxa, sub_self]
    · have hxb : b ≤ x := by
        by_contra! h
        exact hx ⟨le_of_lt (lt_of_not_ge hxa), h.le⟩
      rw [bzero (show b - h + h ≤ x by linarith), bzero (hab.trans hxb), sub_self]

private theorem finite_cut_squeeze {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {a b h : ℝ} (hh : 0 < h) (hab : a + h ≤ b) :
    let R (r : ℝ) := ∑ i ∈ s, w i * max (r - d i) 0
    let C := ∑ i ∈ s, w i * (if a ≤ d i ∧ d i ≤ b then 1 else 0)
    ((R b - R (b - h)) - (R (a + h) - R a)) / h ≤ C ∧
      C ≤ ((R (b + h) - R b) - (R a - R (a - h))) / h := by
  dsimp only
  rw [div_le_iff₀ hh, le_div_iff₀ hh]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    have hc := mul_le_mul_of_nonneg_left (atom_squeeze hh.le hab (x := d i)).1 (hw i hi)
    dsimp only at hc
    split_ifs with h <;> simp [h] at hc ⊢ <;> linarith
  · apply Finset.sum_le_sum
    intro i hi
    have hc := mul_le_mul_of_nonneg_left (atom_squeeze hh.le hab (x := d i)).2 (hw i hi)
    dsimp only at hc
    split_ifs with h <;> simp [h] at hc ⊢ <;> linarith

private theorem secants_close {F : ℝ → ℝ} {c v ε : ℝ} (hF : HasDerivAt F v c) (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      |(F (c + h) - F c) / h - v| < ε ∧ |(F c - F (c - h)) / h - v| < ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF.tendsto_slope_zero ε hε
  refine ⟨δ, hδ, fun h hh hhδ => ⟨?_, ?_⟩⟩
  · have hp := hclose (show h ∈ ({0} : Set ℝ)ᶜ by simpa using hh.ne')
      (by simpa [Real.dist_eq, abs_of_pos hh] using hhδ)
    simpa [Real.dist_eq, smul_eq_mul, div_eq_inv_mul] using hp
  · have hp := hclose (show -h ∈ ({0} : Set ℝ)ᶜ by simpa using hh.ne')
      (by simpa [Real.dist_eq, abs_of_pos hh] using hhδ)
    rw [Real.dist_eq, smul_eq_mul, ← div_eq_inv_mul, div_neg, ← neg_div, neg_sub,
      ← sub_eq_add_neg] at hp
    exact hp

private theorem tendsto_interior_cut {ι α : Type*} {l : Filter α}
    (s : α → Finset ι) (w d : α → ι → ℝ) (A B : α → ℝ)
    (hw : ∀ᶠ t in l, ∀ i ∈ s t, 0 ≤ w t i)
    {F : ℝ → ℝ} {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {fa fb : ℝ} (hFa : HasDerivAt F fa (a : ℝ)) (hFb : HasDerivAt F fb (b : ℝ))
    (hF : ∀ r : ℚ, 0 < r → r < 1 →
      Tendsto (fun t => (∑ i ∈ s t, w t i * max ((r : ℝ) - d t i) 0) - (A t + (r : ℝ) * B t))
        l (𝓝 (F (r : ℝ)))) :
    Tendsto (fun t => (∑ j ∈ s t, w t j * (if (a : ℝ) ≤ d t j ∧ d t j ≤ (b : ℝ) then 1 else 0))) l (𝓝 (fb - fa)) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbR : (b : ℝ) < 1 := by exact_mod_cast hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ηa, hηa, hsa⟩ := secants_close hFa (show 0 < ε / 4 by linarith)
  obtain ⟨ηb, hηb, hsb⟩ := secants_close hFb (show 0 < ε / 4 by linarith)
  let δ := min (min ηa ηb) (min (min (a : ℝ) (1 - (b : ℝ))) ((b : ℝ) - a))
  have hδ : 0 < δ := lt_min (lt_min hηa hηb)
    (lt_min (lt_min haR (by linarith)) (by linarith))
  obtain ⟨q, hq, hqδ⟩ := exists_rat_btwn hδ
  have hq' : 0 < q := by exact_mod_cast hq
  have hq_small : (q : ℝ) < ηa ∧ (q : ℝ) < ηb ∧
      (q : ℝ) < (a : ℝ) ∧ (q : ℝ) < 1 - (b : ℝ) ∧ (q : ℝ) < (b : ℝ) - a := by
    simpa only [δ, lt_min_iff, and_assoc] using hqδ
  obtain ⟨hqa, hqb, hq₁, hq₂, hq₃⟩ := hq_small
  have ha_sub : 0 < a - q := by
    exact sub_pos.mpr (by exact_mod_cast hq₁)
  have hb_add : b + q < 1 := by
    have hr : (b : ℝ) + (q : ℝ) < 1 := by linarith
    exact_mod_cast hr
  have ha_add_b : a + q < b := by
    have hr : (a : ℝ) + (q : ℝ) < (b : ℝ) := by linarith
    exact_mod_cast hr
  have hb_sub_a : a < b - q := by linarith
  have hFa' := hF a ha (hab.trans hb)
  have hFb' := hF b (ha.trans hab) hb
  have hFap := hF (a + q) (by linarith) (ha_add_b.trans hb)
  have hFam := hF (a - q) ha_sub (by linarith)
  have hFbp := hF (b + q) (by linarith) hb_add
  have hFbm := hF (b - q) (ha.trans hb_sub_a) (by linarith)
  let low := ((F b - F ((b : ℝ) - q)) - (F ((a : ℝ) + q) - F a)) / (q : ℝ)
  let high := ((F ((b : ℝ) + q) - F b) - (F a - F ((a : ℝ) - q))) / (q : ℝ)
  let L t x := ∑ i ∈ s t, w t i * max (x - d t i) 0
  have heq_low (t : α) :
      ((L t b - (A t + (b : ℝ) * B t) -
          (L t ((b : ℝ) - q) - (A t + ((b : ℝ) - q) * B t))) -
        (L t ((a : ℝ) + q) - (A t + ((a : ℝ) + q) * B t) -
          (L t a - (A t + (a : ℝ) * B t)))) / (q : ℝ) =
      ((L t b - L t ((b : ℝ) - q)) - (L t ((a : ℝ) + q) - L t a)) / (q : ℝ) := by
    congr 1
    ring
  have heq_high (t : α) :
      ((L t ((b : ℝ) + q) - (A t + ((b : ℝ) + q) * B t) -
          (L t b - (A t + (b : ℝ) * B t))) -
        (L t a - (A t + (a : ℝ) * B t) -
          (L t ((a : ℝ) - q) - (A t + ((a : ℝ) - q) * B t)))) / (q : ℝ) =
      ((L t ((b : ℝ) + q) - L t b) - (L t a - L t ((a : ℝ) - q))) / (q : ℝ) := by
    congr 1
    ring
  have hl :
      Tendsto (fun t => ((L t b - L t ((b : ℝ) - q)) -
        (L t ((a : ℝ) + q) - L t a)) / (q : ℝ)) l (𝓝 low) := by
    have := (((hFb'.sub hFbm).sub (hFap.sub hFa')).div_const (q : ℝ))
    simpa only [Rat.cast_add, Rat.cast_sub, ← heq_low] using this
  have hu :
      Tendsto (fun t => ((L t ((b : ℝ) + q) - L t b) -
        (L t a - L t ((a : ℝ) - q))) / (q : ℝ)) l (𝓝 high) := by
    have := (((hFbp.sub hFb').sub (hFa'.sub hFam)).div_const (q : ℝ))
    simpa only [Rat.cast_add, Rat.cast_sub, ← heq_high] using this
  have hlNear : fb - fa - ε / 2 < low := by
    have ha₁ := (abs_lt.mp (hsa (q : ℝ) hq hqa).1).2
    have hb₁ := (abs_lt.mp (hsb (q : ℝ) hq hqb).2).1
    dsimp [low]
    rw [sub_div]
    linarith
  have huNear : high < fb - fa + ε / 2 := by
    have ha₁ := (abs_lt.mp (hsa (q : ℝ) hq hqa).2).1
    have hb₁ := (abs_lt.mp (hsb (q : ℝ) hq hqb).1).2
    dsimp [high]
    rw [sub_div]
    linarith
  filter_upwards [hw, (Metric.tendsto_nhds.mp hl) (ε / 2) (by linarith),
    (Metric.tendsto_nhds.mp hu) (ε / 2) (by linarith)] with t ht ht₁ ht₂
  have hcuts := finite_cut_squeeze (s t) (w t) (d t) ht hq (by linarith : (a : ℝ) + q ≤ b)
  rw [Real.dist_eq, abs_lt] at ht₁ ht₂ ⊢
  change ((L t b - L t ((b : ℝ) - q)) - (L t ((a : ℝ) + q) - L t a)) / (q : ℝ) ≤
      (∑ j ∈ s t, w t j * (if (a : ℝ) ≤ d t j ∧ d t j ≤ (b : ℝ) then 1 else 0)) ∧
        (∑ j ∈ s t, w t j * (if (a : ℝ) ≤ d t j ∧ d t j ≤ (b : ℝ) then 1 else 0)) ≤
          ((L t ((b : ℝ) + q) - L t b) - (L t a - L t ((a : ℝ) - q))) / (q : ℝ) at hcuts
  exact ⟨by linarith [hcuts.1, ht₁.1], by linarith [hcuts.2, ht₂.2]⟩

private theorem finite_cut_split {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {a b c : ℝ} (hbc : b ≤ c) :
    let C (u v : ℝ) := ∑ i ∈ s, w i * (if u ≤ d i ∧ d i ≤ v then 1 else 0)
    C a b ≤ C a c ∧ C a c ≤ C a b + C b c := by
  dsimp only
  rw [← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    split_ifs with h₁ h₂ <;> try norm_num
    exact False.elim (h₂ ⟨h₁.1, h₁.2.trans hbc⟩)
  · apply Finset.sum_le_sum
    intro i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    by_cases hx : a ≤ d i ∧ d i ≤ c
    · by_cases h : d i ≤ b
      · have hleft : a ≤ d i ∧ d i ≤ b := ⟨hx.1, h⟩
        simp only [if_pos hx, if_pos hleft]
        split_ifs <;> norm_num
      · have hright : b ≤ d i ∧ d i ≤ c := ⟨le_of_not_ge h, hx.2⟩
        simp only [if_pos hx, if_pos hright]
        split_ifs <;> norm_num
    · rw [if_neg hx]
      split_ifs <;> norm_num

private theorem collar_cut_le_tent {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {b c h : ℝ} (hb : c - h / 2 ≤ b) :
    (∑ i ∈ s, w i * (if b ≤ d i ∧ d i ≤ c then 1 else 0)) * (h / 2) ≤
      ∑ i ∈ s, w i * (if d i ≤ c then max (h - |d i - c|) 0 else 0) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  by_cases hbc : b ≤ d i ∧ d i ≤ c
  · rw [if_pos hbc, if_pos hbc.2, one_mul, abs_of_nonpos (sub_nonpos.mpr hbc.2)]
    exact (by linarith [hbc.1] : h / 2 ≤ h - -(d i - c)).trans (le_max_left _ _)
  · rw [if_neg hbc, zero_mul]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl

private theorem kernel_primitive_deriv {K : ℝ → ℝ} (hK : Continuous K) (r : ℝ) :
    HasDerivAt (fun x => ∫ u in 0..x, ∫ z in 0..u, K z) (∫ z in 0..r, K z) r := by
  let G (u : ℝ) := ∫ z in 0..u, K z
  have hGd (u : ℝ) : HasDerivAt G (K u) u :=
    intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 u)
      hK.stronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun u => (hGd u).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 r)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt

private theorem tendsto_anchored_cut {ι α : Type*} {l : Filter α}
    (s : α → Finset ι) (w d : α → ι → ℝ)
    (hw : ∀ᶠ t in l, ∀ i ∈ s t, 0 ≤ w t i)
    {K : ℝ → ℝ} (hK : Continuous K) (hK₀ : ∀ x, 0 ≤ K x) (hK₁ : ∀ x, K x ≤ 1)
    {a : ℚ} (ha : a < 1)
    (hint : ∀ b : ℚ, a < b → b < 1 →
      Tendsto (fun t => (∑ j ∈ s t, w t j * (if (a : ℝ) ≤ d t j ∧ d t j ≤ (b : ℝ) then 1 else 0)))
        l (𝓝 (∫ x in (a : ℝ)..(b : ℝ), K x)))
    (hcol : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ t in l, (∑ i ∈ s t, w t i * (if d t i ≤ 1 then max (h - |d t i - 1|) 0 else 0)) <
        ε * (h / 2)) :
    Tendsto (fun t => (∑ j ∈ s t, w t j * (if (a : ℝ) ≤ d t j ∧ d t j ≤ 1 then 1 else 0)))
      l (𝓝 (∫ x in (a : ℝ)..(1 : ℝ), K x)) := by
  have haR : (a : ℝ) < 1 := by exact_mod_cast ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h, hh, hsmall⟩ := hcol (ε / 4) (by linarith)
  have hroom : max (max (a : ℝ) (1 - h / 2)) (1 - ε / 4) < 1 :=
    max_lt (max_lt haR (by linarith)) (by linarith)
  obtain ⟨b, hbL, hbR⟩ := exists_rat_btwn hroom
  have habR : (a : ℝ) < (b : ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hbL)
  have hbc : 1 - h / 2 ≤ (b : ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hbL.le)
  have hbnear : 1 - ε / 4 < (b : ℝ) := (le_max_right _ _).trans_lt hbL
  have hab : a < b := by exact_mod_cast habR
  have hb : b < 1 := by exact_mod_cast hbR
  have hjoin := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hK.intervalIntegrable (a : ℝ) (b : ℝ)) (hK.intervalIntegrable (b : ℝ) 1)
  have htail₀ : 0 ≤ ∫ x in (b : ℝ)..(1 : ℝ), K x :=
    intervalIntegral.integral_nonneg_of_forall hbR.le hK₀
  have htail₁ : (∫ x in (b : ℝ)..(1 : ℝ), K x) ≤ 1 - (b : ℝ) := by
    simpa using intervalIntegral.integral_mono (μ := volume) hbR.le
      (hK.intervalIntegrable (b : ℝ) 1) intervalIntegrable_const hK₁
  filter_upwards [hw, hsmall, Metric.tendsto_nhds.mp (hint b hab hb) (ε / 4) (by linarith)]
    with t ht htcol htint
  have hcut := finite_cut_split (s t) (w t) (d t) ht (a := (a : ℝ)) hbR.le
  have htail := collar_cut_le_tent (s t) (w t) (d t) ht hbc
  have hmass : (∑ j ∈ s t, w t j * (if (b : ℝ) ≤ d t j ∧ d t j ≤ 1 then 1 else 0)) < ε / 4 :=
    lt_of_mul_lt_mul_right (htail.trans_lt htcol) (by linarith : 0 ≤ h / 2)
  rw [Real.dist_eq, abs_lt] at htint ⊢
  exact ⟨by linarith [hcut.1, htint.1], by linarith [hcut.2, htint.2]⟩

/-- Interior signed ramp limit, with the affine part in the width
left free. It is the curvature of the short-window second moment that
determines the pair law. -/
def H1 : Prop := RiemannHypothesis →
  ∃ A B : ℝ → ℝ, ∀ r : ℚ, 0 < r → r < 1 →
    Tendsto (fun T : ℝ =>
      let S := (finite_ordinate_support T).toFinset
      let weight (p : ℝ × ℝ) :=
        ((zetaCriticalZeroMultiplicity p.1 : ℝ) * zetaCriticalZeroMultiplicity p.2) /
          ((T / (2 * Real.pi)) * Real.log T)
      let gap (p : ℝ × ℝ) := (p.2 - p.1) / (2 * Real.pi / Real.log T)
      (∑ p ∈ S.product S, weight p * max ((r : ℝ) - gap p) 0) - (A T + (r : ℝ) * B T))
      atTop (𝓝 (∫ u in (0 : ℝ)..(r : ℝ), ∫ z in (0 : ℝ)..u, guePairKernel z))

/-- The contribution of signed gaps at or below one to the local
cross moment for windows one mean spacing apart is small compared with
their width. -/
def H2 : Prop := RiemannHypothesis →
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < 1 ∧
    ∀ᶠ T : ℝ in atTop,
      let S := (finite_ordinate_support T).toFinset
      let weight (p : ℝ × ℝ) :=
        ((zetaCriticalZeroMultiplicity p.1 : ℝ) * zetaCriticalZeroMultiplicity p.2) /
          ((T / (2 * Real.pi)) * Real.log T)
      let gap (p : ℝ × ℝ) := (p.2 - p.1) / (2 * Real.pi / Real.log T)
      (∑ p ∈ S.product S, weight p * (if gap p ≤ 1 then max (h - |gap p - 1|) 0 else 0)) <
        ε * (h / 2)

theorem main : H1 → H2 →
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1.H2 := by
  intro hi he rh q hq hq₁
  obtain ⟨A, B, hlim⟩ := hi rh
  let s (T : ℝ) :=
    let S := (finite_ordinate_support T).toFinset
    S.product S
  let w (T : ℝ) (p : ℝ × ℝ) :=
    ((zetaCriticalZeroMultiplicity p.1 : ℝ) * zetaCriticalZeroMultiplicity p.2) /
      ((T / (2 * Real.pi)) * Real.log T)
  let d (T : ℝ) (p : ℝ × ℝ) := (p.2 - p.1) / (2 * Real.pi / Real.log T)
  have ht : ∀ᶠ T : ℝ in atTop, 1 < T := eventually_gt_atTop 1
  have hw : ∀ᶠ T : ℝ in atTop, ∀ p ∈ s T, 0 ≤ w T p := ht.mono fun T hT p _ => by
    have hT₀ : 0 < T := by linarith
    have hlog := Real.log_pos hT
    dsimp [w]
    positivity
  have hcol (ε : ℝ) (hε : 0 < ε) :
      ∃ h : ℝ, 0 < h ∧
        ∀ᶠ T : ℝ in atTop, (∑ p ∈ s T, w T p * (if d T p ≤ 1 then max (h - |d T p - 1|) 0 else 0)) <
          ε * (h / 2) := by
    obtain ⟨h, hh, _, htent⟩ := he rh ε hε
    exact ⟨h, hh, htent⟩
  have hint (b : ℚ) (hqb : q < b) (hb : b < 1) :
      Tendsto (fun T : ℝ =>
        ∑ p ∈ s T, w T p * (if (q : ℝ) ≤ d T p ∧ d T p ≤ (b : ℝ) then 1 else 0))
        atTop (𝓝 (∫ x in (q : ℝ)..(b : ℝ), guePairKernel x)) := by
    have hder := kernel_primitive_deriv guePairKernel_continuous
    have hcore := tendsto_interior_cut s w d A B hw hq hqb hb (hder (q : ℝ)) (hder (b : ℝ)) hlim
    have hjoin := intervalIntegral.integral_add_adjacent_intervals
      (guePairKernel_intervalIntegrable 0 (q : ℝ))
      (guePairKernel_intervalIntegrable (q : ℝ) (b : ℝ))
    have hdiff : (∫ x in (0 : ℝ)..(b : ℝ), guePairKernel x) -
        (∫ x in (0 : ℝ)..(q : ℝ), guePairKernel x) =
          ∫ x in (q : ℝ)..(b : ℝ), guePairKernel x := by linarith
    simpa only [hdiff] using hcore
  have hAnchor := tendsto_anchored_cut s w d hw guePairKernel_continuous
    (fun x => (guePairKernel_even_and_mem_Icc x).2.1)
    (fun x => (guePairKernel_even_and_mem_Icc x).2.2) hq₁ hint hcol
  apply hAnchor.congr'
  filter_upwards [ht] with T hT
  exact (zetaPairCorrelationCount_eq_scaled hT (q : ℝ) 1).symm

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R1_H2_R1
