import OMAStatements.S_mo_430767
import Mathlib

namespace OMA.P_mo_430767

open Set Filter Topology

private noncomputable def pMap (u t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then 3 * (1 / 2 + u) * t
  else if t ≤ 2 / 3 then (1 / 2 + u) - 6 * u * (t - 1 / 3)
  else (1 / 2 - u) + 3 * (1 / 2 + u) * (t - 2 / 3)

private lemma continuous_pMap (u : ℝ) : Continuous (pMap u) := by
  unfold pMap
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro x hx
    rw [hx]
    ring
  · intro x hx
    rw [hx]
    have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
    rw [if_pos hle]
    ring

private lemma pMap_zero (u : ℝ) : pMap u 0 = 0 := by
  unfold pMap
  rw [if_pos (by norm_num)]
  ring

private lemma pMap_one_third (u : ℝ) : pMap u (1 / 3) = 1 / 2 + u := by
  unfold pMap
  rw [if_pos le_rfl]
  ring

private lemma pMap_two_thirds (u : ℝ) : pMap u (2 / 3) = 1 / 2 - u := by
  unfold pMap
  rw [if_neg (by norm_num), if_pos le_rfl]
  ring

private lemma pMap_one (u : ℝ) : pMap u 1 = 1 := by
  unfold pMap
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  ring

private lemma pMap_mem_Icc {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : pMap u t ∈ Icc (0 : ℝ) 1 := by
  unfold pMap
  split_ifs with h1 h2
  · constructor <;> nlinarith
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma pMap_pos_of_pos {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (ht0 : 0 < t) : 0 < pMap u t := by
  unfold pMap
  split_ifs with h1 h2 <;> nlinarith

private lemma pMap_lt_one_of_lt_one {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (ht1 : t < 1) : pMap u t < 1 := by
  unfold pMap
  split_ifs with h1 h2 <;> nlinarith

private lemma pMap_le_peak {u t : ℝ} (hu0 : 0 < u)
    (ht2 : t ≤ 2 / 3) : pMap u t ≤ 1 / 2 + u := by
  unfold pMap
  split_ifs with h1 <;> nlinarith

private lemma pMap_ge_valley {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (ht2 : 2 / 3 ≤ t) : 1 / 2 - u ≤ pMap u t := by
  unfold pMap
  split_ifs with h1 h2 <;> nlinarith

private lemma pMap_strictMono_left {u t₁ t₂ : ℝ} (hu0 : 0 < u)
    (ht₁ : t₁ ≤ 1 / 3) (ht₂ : t₂ ≤ 1 / 3) (hlt : t₁ < t₂) :
    pMap u t₁ < pMap u t₂ := by
  unfold pMap
  rw [if_pos ht₁, if_pos ht₂]
  nlinarith

private lemma pMap_eq_of_comp {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hv0 : 0 < v) (hv1 : v < 1 / 2)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) 1)
    (hcomp : ∀ t ∈ Icc (0 : ℝ) 1, pMap v (g t) = pMap u t) : u = v := by
  have hg0 : g 0 = 0 := by
    have h0 := hcomp 0 ⟨le_rfl, zero_le_one⟩
    rw [pMap_zero] at h0
    have hm := hg_mem 0 ⟨le_rfl, zero_le_one⟩
    by_contra hne
    have hpos : 0 < g 0 := lt_of_le_of_ne hm.1 (Ne.symm hne)
    linarith [pMap_pos_of_pos hv0 hv1 hpos]
  have hg1 : g 1 = 1 := by
    have h1 := hcomp 1 ⟨zero_le_one, le_rfl⟩
    rw [pMap_one] at h1
    have hm := hg_mem 1 ⟨zero_le_one, le_rfl⟩
    by_contra hne
    have hlt : g 1 < 1 := lt_of_le_of_ne hm.2 hne
    linarith [pMap_lt_one_of_lt_one hv0 hv1 hlt]
  by_contra huv
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have hg_ne : ∀ t ∈ Icc (0 : ℝ) (2 / 3), g t ≠ 1 / 3 := by
      intro t ht hEq
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      have h1 := hcomp t ht01
      rw [hEq, pMap_one_third] at h1
      have h2 := pMap_le_peak hu0 ht.2
      linarith
    have hg23_lt : g (2 / 3) < 1 / 3 := by
      by_contra hge
      push Not at hge
      have hsub : Icc (0 : ℝ) (2 / 3) ⊆ Icc 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
      have hmem : (1 / 3 : ℝ) ∈ Icc (g 0) (g (2 / 3)) := ⟨by linarith [hg0], hge⟩
      obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (hg_cont.mono hsub) hmem
      exact hg_ne t ht hgt'
    have hsub2 : Icc (2 / 3 : ℝ) 1 ⊆ Icc 0 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hmem2 : (2 / 3 : ℝ) ∈ Icc (g (2 / 3)) (g 1) := ⟨by linarith, by linarith [hg1]⟩
    obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc (by norm_num : (2 / 3 : ℝ) ≤ 1)
      (hg_cont.mono hsub2) hmem2
    have h1 := hcomp t₀ (hsub2 ht₀)
    rw [hgt₀, pMap_two_thirds] at h1
    have h2 := pMap_ge_valley hu0 hu1 ht₀.1
    linarith
  · have hg13_gt : 2 / 3 < g (1 / 3) := by
      by_contra hle
      push Not at hle
      have ht13 : (1 / 3 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
      have h1 := hcomp (1 / 3) ht13
      rw [pMap_one_third] at h1
      have h2 := pMap_le_peak hv0 hle
      linarith
    have hsub1 : Icc (0 : ℝ) (1 / 3) ⊆ Icc 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have hmem2 : (2 / 3 : ℝ) ∈ Icc (g 0) (g (1 / 3)) := ⟨by linarith [hg0], le_of_lt hg13_gt⟩
    obtain ⟨t₂, ht₂, hgt₂⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (hg_cont.mono hsub1) hmem2
    have hsub2 : Icc (0 : ℝ) t₂ ⊆ Icc 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2, ht₂.2]⟩
    have hmem1 : (1 / 3 : ℝ) ∈ Icc (g 0) (g t₂) := ⟨by linarith [hg0], by linarith [hgt₂]⟩
    obtain ⟨t₁, ht₁, hgt₁⟩ := intermediate_value_Icc ht₂.1 (hg_cont.mono hsub2) hmem1
    have ht₁_lt_t₂ : t₁ < t₂ := by
      refine lt_of_le_of_ne ht₁.2 ?_
      intro hEq
      rw [hEq] at hgt₁
      linarith
    have hmono := pMap_strictMono_left hu0 (le_trans ht₁.2 ht₂.2) ht₂.2 ht₁_lt_t₂
    have hv1' := hcomp t₁ (hsub2 ht₁)
    have hv2' := hcomp t₂ (hsub1 ht₂)
    rw [hgt₁, pMap_one_third] at hv1'
    rw [hgt₂, pMap_two_thirds] at hv2'
    linarith

private noncomputable def hat (a b t : ℝ) : ℝ :=
  max 0 (min (2 * (t - a) / (b - a)) (2 * (b - t) / (b - a)))

private lemma continuous_hat (a b : ℝ) : Continuous (hat a b) := by
  unfold hat
  fun_prop

private lemma hat_nonneg (a b t : ℝ) : 0 ≤ hat a b t := le_max_left _ _

private lemma hat_le_one {a b t : ℝ} (hab : a < b) : hat a b t ≤ 1 := by
  unfold hat
  refine max_le (by norm_num) ?_
  have hba : 0 < b - a := sub_pos.2 hab
  have hsum : 2 * (t - a) / (b - a) + 2 * (b - t) / (b - a) = 2 := by
    field_simp [hba.ne']
    ring
  rcases le_total (2 * (t - a) / (b - a)) (2 * (b - t) / (b - a)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

private lemma hat_eq_zero_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : hat a b t = 0 := by
  unfold hat
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : 2 * (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
  exact max_eq_left (le_trans (min_le_left _ _) h1)

private lemma hat_eq_zero_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : hat a b t = 0 := by
  unfold hat
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : 2 * (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
  exact max_eq_left (le_trans (min_le_right _ _) h1)

private lemma hat_pos_iff {a b t : ℝ} (hab : a < b) : 0 < hat a b t ↔ a < t ∧ t < b := by
  unfold hat
  have hba : 0 < b - a := sub_pos.2 hab
  rw [lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, div_pos_iff_of_pos_right hba,
    div_pos_iff_of_pos_right hba]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private noncomputable def hatPer (a b x : ℝ) : ℝ := hat a b (Int.fract x)

private lemma hatPer_periodic (a b : ℝ) : Function.Periodic (hatPer a b) 1 := by
  intro x
  simp [hatPer]

private lemma continuous_hatPer {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Continuous (hatPer a b) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hfx : Int.fract x = 0
  · have hx_eq : x = (⌊x⌋ : ℝ) := by
      have := Int.fract_add_floor x
      linarith
    have hval : hatPer a b x = 0 := by
      rw [hatPer, hfx]
      exact hat_eq_zero_of_le hab ha
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hba : 0 < b - a := sub_pos.2 hab
    refine ⟨min (1 / 2) (ε * (b - a) / 2), lt_min (by norm_num) (by positivity), fun y hy => ?_⟩
    rw [hval, Real.dist_eq, sub_zero, hatPer, abs_of_nonneg (hat_nonneg _ _ _)]
    rw [Real.dist_eq] at hy
    have h1 : |y - x| < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : |y - x| < ε * (b - a) / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    rcases le_or_gt (⌊x⌋ : ℝ) y with hle | hlt
    · have hfl : ⌊y⌋ = ⌊x⌋ := by
        rw [Int.floor_eq_iff]
        have := (abs_lt.1 h1).2
        exact ⟨hle, by linarith [hx_eq]⟩
      have hfr : Int.fract y = y - x := by
        rw [Int.fract, hfl, ← hx_eq]
      have hbound : hat a b (Int.fract y) ≤ max 0 (2 * (Int.fract y - a) / (b - a)) :=
        max_le_max_left 0 (min_le_left _ _)
      have hlt' : 2 * (Int.fract y - a) / (b - a) < ε := by
        rw [div_lt_iff₀ hba]
        have := (abs_lt.1 h2).2
        linarith
      exact lt_of_le_of_lt hbound (max_lt hε hlt')
    · have hfl : ⌊y⌋ = ⌊x⌋ - 1 := by
        rw [Int.floor_eq_iff]
        have := (abs_lt.1 h1).1
        push_cast
        exact ⟨by linarith [hx_eq], by linarith [hx_eq]⟩
      have hfr : Int.fract y = 1 - (x - y) := by
        rw [Int.fract, hfl]
        push_cast
        linarith [hx_eq]
      have hbound : hat a b (Int.fract y) ≤ max 0 (2 * (b - Int.fract y) / (b - a)) :=
        max_le_max_left 0 (min_le_right _ _)
      have hlt' : 2 * (b - Int.fract y) / (b - a) < ε := by
        rw [div_lt_iff₀ hba]
        have := (abs_lt.1 h2).1
        linarith
      exact lt_of_le_of_lt hbound (max_lt hε hlt')
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfx)
    have hx_gt : (⌊x⌋ : ℝ) < x := by linarith [Int.fract_add_floor x]
    have hx_lt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hEv : hatPer a b =ᶠ[𝓝 x] fun y => hat a b (y - (⌊x⌋ : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hx_gt hx_lt] with y ⟨hy1, hy2⟩
      have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hy1.le, hy2⟩
      simp [hatPer, Int.fract, hfl]
    exact ((continuous_hat a b).comp (continuous_id.sub continuous_const)).continuousAt.congr
      hEv.symm

private noncomputable def gMap (a b : ℝ) : AddCircle (1 : ℝ) → ℝ :=
  (hatPer_periodic a b).lift

private lemma gMap_coe (a b x : ℝ) : gMap a b (x : AddCircle (1 : ℝ)) = hatPer a b x :=
  (hatPer_periodic a b).lift_coe x

private lemma gMap_nonneg (a b : ℝ) (z : AddCircle (1 : ℝ)) : 0 ≤ gMap a b z := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  change 0 ≤ gMap a b (x : AddCircle (1 : ℝ))
  rw [gMap_coe]
  exact hat_nonneg _ _ _

private lemma continuous_gMap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Continuous (gMap a b) := by
  have hq : Topology.IsQuotientMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))
  rw [hq.continuous_iff]
  have hcomp : gMap a b ∘ ((↑) : ℝ → AddCircle (1 : ℝ)) = hatPer a b := by
    ext x; exact gMap_coe a b x
  rw [hcomp]
  exact continuous_hatPer ha hab hb

private noncomputable def h0 (p : AddCircle (1 : ℝ) × unitInterval) : ℝ :=
  min (gMap 0 (1 / 3) p.1) (hat 0 (1 / 2) p.2)

private noncomputable def h1 (p : AddCircle (1 : ℝ) × unitInterval) : ℝ :=
  min (gMap (1 / 3) (2 / 3) p.1) (hat 0 (1 / 2) p.2)

private noncomputable def h2 (p : AddCircle (1 : ℝ) × unitInterval) : ℝ :=
  min (gMap (2 / 3) 1 p.1) (hat 0 (1 / 2) p.2)

private noncomputable def fRaw (p : AddCircle (1 : ℝ) × unitInterval) : ℝ :=
  pMap (1 / 8) (h0 p) + pMap (1 / 4) (h1 p) + pMap (3 / 8) (h2 p)

private lemma continuous_h0 : Continuous h0 :=
  ((continuous_gMap (by norm_num) (by norm_num) (by norm_num)).comp continuous_fst).min
    ((continuous_hat 0 (1 / 2)).comp (continuous_subtype_val.comp continuous_snd))

private lemma continuous_h1 : Continuous h1 :=
  ((continuous_gMap (by norm_num) (by norm_num) (by norm_num)).comp continuous_fst).min
    ((continuous_hat 0 (1 / 2)).comp (continuous_subtype_val.comp continuous_snd))

private lemma continuous_h2 : Continuous h2 :=
  ((continuous_gMap (by norm_num) (by norm_num) (by norm_num)).comp continuous_fst).min
    ((continuous_hat 0 (1 / 2)).comp (continuous_subtype_val.comp continuous_snd))

private lemma continuous_fRaw : Continuous fRaw :=
  (((continuous_pMap (1 / 8)).comp continuous_h0).add
    ((continuous_pMap (1 / 4)).comp continuous_h1)).add
    ((continuous_pMap (3 / 8)).comp continuous_h2)

private lemma h0_mem_Icc (p : AddCircle (1 : ℝ) × unitInterval) : h0 p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (gMap_nonneg _ _ p.1) (hat_nonneg _ _ _),
    le_trans (min_le_right _ _) (hat_le_one (by norm_num))⟩

private lemma h1_mem_Icc (p : AddCircle (1 : ℝ) × unitInterval) : h1 p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (gMap_nonneg _ _ p.1) (hat_nonneg _ _ _),
    le_trans (min_le_right _ _) (hat_le_one (by norm_num))⟩

private lemma h2_mem_Icc (p : AddCircle (1 : ℝ) × unitInterval) : h2 p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (gMap_nonneg _ _ p.1) (hat_nonneg _ _ _),
    le_trans (min_le_right _ _) (hat_le_one (by norm_num))⟩

private lemma fRaw_mem_Icc (p : AddCircle (1 : ℝ) × unitInterval) : fRaw p ∈ Icc (0 : ℝ) 1 := by
  rcases p with ⟨z, y⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  set t := Int.fract x
  have hg0 : gMap 0 (1 / 3) (x : AddCircle (1 : ℝ)) = hat 0 (1 / 3) t := gMap_coe _ _ _
  have hg1 : gMap (1 / 3) (2 / 3) (x : AddCircle (1 : ℝ)) = hat (1 / 3) (2 / 3) t := gMap_coe _ _ _
  have hg2 : gMap (2 / 3) 1 (x : AddCircle (1 : ℝ)) = hat (2 / 3) 1 t := gMap_coe _ _ _
  by_cases h13 : t ≤ 1 / 3
  · have hz1 : h1 ((x : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h1
      rw [hg1, hat_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) h13,
        min_eq_left (hat_nonneg _ _ _)]
    have hz2 : h2 ((x : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h2
      rw [hg2, hat_eq_zero_of_le (by norm_num : (2 / 3 : ℝ) < 1) (by linarith),
        min_eq_left (hat_nonneg _ _ _)]
    simp only [fRaw, hz1, hz2, pMap_zero, add_zero]
    exact pMap_mem_Icc (by norm_num) (by norm_num) (h0_mem_Icc _).1 (h0_mem_Icc _).2
  · by_cases h23 : t ≤ 2 / 3
    · have hz0 : h0 ((x : AddCircle (1 : ℝ)), y) = 0 := by
        unfold h0
        rw [hg0, hat_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 3) (le_of_not_ge h13),
          min_eq_left (hat_nonneg _ _ _)]
      have hz2 : h2 ((x : AddCircle (1 : ℝ)), y) = 0 := by
        unfold h2
        rw [hg2, hat_eq_zero_of_le (by norm_num : (2 / 3 : ℝ) < 1) h23,
          min_eq_left (hat_nonneg _ _ _)]
      simp only [fRaw, hz0, hz2, pMap_zero, zero_add, add_zero]
      exact pMap_mem_Icc (by norm_num) (by norm_num) (h1_mem_Icc _).1 (h1_mem_Icc _).2
    · have hz0 : h0 ((x : AddCircle (1 : ℝ)), y) = 0 := by
        unfold h0
        rw [hg0, hat_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 3) (by linarith),
          min_eq_left (hat_nonneg _ _ _)]
      have hz1 : h1 ((x : AddCircle (1 : ℝ)), y) = 0 := by
        unfold h1
        rw [hg1, hat_eq_zero_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3) (le_of_not_ge h23),
          min_eq_left (hat_nonneg _ _ _)]
      simp only [fRaw, hz0, hz1, pMap_zero, zero_add]
      exact pMap_mem_Icc (by norm_num) (by norm_num) (h2_mem_Icc _).1 (h2_mem_Icc _).2

private noncomputable def fCyl (p : AddCircle (1 : ℝ) × unitInterval) : unitInterval :=
  ⟨fRaw p, fRaw_mem_Icc p⟩

private lemma continuous_fCyl : Continuous fCyl :=
  continuous_fRaw.subtype_mk _

private def A0 : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc 0 (1 / 3)
private def A1 : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (1 / 3) (2 / 3)
private def A2 : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (2 / 3) 1

private def D0 : Set (AddCircle (1 : ℝ) × unitInterval) :=
  {p | p.1 ∈ A0 ∧ (p.2 : ℝ) ≤ 1 / 2}

private def D1 : Set (AddCircle (1 : ℝ) × unitInterval) :=
  {p | p.1 ∈ A1 ∧ (p.2 : ℝ) ≤ 1 / 2}

private def D2 : Set (AddCircle (1 : ℝ) × unitInterval) :=
  {p | p.1 ∈ A2 ∧ (p.2 : ℝ) ≤ 1 / 2}

private def V0 : Set (AddCircle (1 : ℝ) × unitInterval) := {p | 0 < h0 p}
private def V1 : Set (AddCircle (1 : ℝ) × unitInterval) := {p | 0 < h1 p}
private def V2 : Set (AddCircle (1 : ℝ) × unitInterval) := {p | 0 < h2 p}

private lemma isOpen_V0 : IsOpen V0 := isOpen_lt continuous_const continuous_h0
private lemma isOpen_V1 : IsOpen V1 := isOpen_lt continuous_const continuous_h1
private lemma isOpen_V2 : IsOpen V2 := isOpen_lt continuous_const continuous_h2

private lemma isClosed_D0 : IsClosed D0 :=
  ((isCompact_Icc.image (f := ((↑) : ℝ → AddCircle (1 : ℝ)))
    continuous_quotient_mk').isClosed.preimage continuous_fst).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

private lemma isClosed_D1 : IsClosed D1 :=
  ((isCompact_Icc.image (f := ((↑) : ℝ → AddCircle (1 : ℝ)))
    continuous_quotient_mk').isClosed.preimage continuous_fst).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

private lemma isClosed_D2 : IsClosed D2 :=
  ((isCompact_Icc.image (f := ((↑) : ℝ → AddCircle (1 : ℝ)))
    continuous_quotient_mk').isClosed.preimage continuous_fst).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

private lemma fract_coe_addCircle (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [Int.fract]
  have h : ((⌊x⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨⌊x⌋, by simp⟩
  rw [QuotientAddGroup.mk_sub, h, sub_zero]

private lemma V0_subset_D0 : V0 ⊆ D0 := by
  rintro ⟨z, y⟩ hp
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V0, mem_ofPred_eq, h0, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 3),
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hp
  exact ⟨⟨Int.fract x, ⟨hp.1.1.le, hp.1.2.le⟩, fract_coe_addCircle x⟩, hp.2.2.le⟩

private lemma V1_subset_D1 : V1 ⊆ D1 := by
  rintro ⟨z, y⟩ hp
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V1, mem_ofPred_eq, h1, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (1 / 3 : ℝ) < 2 / 3),
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hp
  exact ⟨⟨Int.fract x, ⟨hp.1.1.le, hp.1.2.le⟩, fract_coe_addCircle x⟩, hp.2.2.le⟩

private lemma V2_subset_D2 : V2 ⊆ D2 := by
  rintro ⟨z, y⟩ hp
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V2, mem_ofPred_eq, h2, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (2 / 3 : ℝ) < 1),
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hp
  exact ⟨⟨Int.fract x, ⟨hp.1.1.le, hp.1.2.le⟩, fract_coe_addCircle x⟩, hp.2.2.le⟩

private lemma V_eq_image {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    {p : AddCircle (1 : ℝ) × unitInterval | 0 < min (gMap a b p.1) (hat 0 (1 / 2) p.2)} =
      (fun q : ℝ × ℝ => ((q.1 : AddCircle (1 : ℝ)), ⟨max 0 (min 1 q.2), by
        constructor <;> [exact le_max_left _ _; exact max_le (by norm_num) (min_le_left _ _)]⟩)) ''
        (Ioo a b ×ˢ Ioo (0 : ℝ) (1 / 2)) := by
  ext ⟨z, y⟩
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    simp only [mem_ofPred_eq, lt_min_iff, gMap_coe, hatPer, hat_pos_iff hab,
      hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hp
    refine ⟨(Int.fract x, (y : ℝ)), ⟨hp.1, hp.2⟩, ?_⟩
    ext
    · exact fract_coe_addCircle x
    · dsimp only
      rw [min_eq_right (by linarith [hp.2.2]), max_eq_right hp.2.1.le]
  · rintro ⟨⟨x, y'⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hEq⟩
    cases hEq
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨le_trans ha hx1.le, lt_of_lt_of_le hx2 hb⟩
    simp only [mem_ofPred_eq, lt_min_iff, gMap_coe, hatPer, hfr, hat_pos_iff hab,
      hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ⟨⟨hx1, hx2⟩, ?_⟩
    rw [min_eq_right (by linarith), max_eq_right hy1.le]
    exact ⟨hy1, hy2⟩

private lemma isConnected_V0 : IsConnected V0 := by
  have hEq : V0 = _ := V_eq_image (a := 0) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [hEq]
  refine ((isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 3)).prod
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2))).image _ ?_
  exact (Continuous.prodMk (continuous_quotient_mk'.comp continuous_fst)
    ((continuous_const.max (continuous_const.min continuous_snd)).subtype_mk _)).continuousOn

private lemma isConnected_V1 : IsConnected V1 := by
  have hEq : V1 = _ := V_eq_image (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [hEq]
  refine ((isConnected_Ioo (by norm_num : (1 / 3 : ℝ) < 2 / 3)).prod
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2))).image _ ?_
  exact (Continuous.prodMk (continuous_quotient_mk'.comp continuous_fst)
    ((continuous_const.max (continuous_const.min continuous_snd)).subtype_mk _)).continuousOn

private lemma isConnected_V2 : IsConnected V2 := by
  have hEq : V2 = _ := V_eq_image (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [hEq]
  refine ((isConnected_Ioo (by norm_num : (2 / 3 : ℝ) < 1)).prod
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 1 / 2))).image _ ?_
  exact (Continuous.prodMk (continuous_quotient_mk'.comp continuous_fst)
    ((continuous_const.max (continuous_const.min continuous_snd)).subtype_mk _)).continuousOn

private lemma tendsto_inv_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring

private lemma D_subset_closure_V {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    {p : AddCircle (1 : ℝ) × unitInterval |
        p.1 ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc a b ∧ (p.2 : ℝ) ≤ 1 / 2} ⊆
      closure {p : AddCircle (1 : ℝ) × unitInterval |
        0 < min (gMap a b p.1) (hat 0 (1 / 2) p.2)} := by
  rintro ⟨z, y⟩ ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, hy2⟩
  rw [mem_closure_iff_seq_limit]
  have hy1 : (0 : ℝ) ≤ y := y.2.1
  have hy2' : (y : ℝ) ≤ 1 / 2 := hy2
  let m : ℝ := (a + b) / 2
  have hm1 : a < m := by dsimp only [m]; linarith
  have hm2 : m < b := by dsimp only [m]; linarith
  let seq : ℕ → AddCircle (1 : ℝ) × unitInterval := fun n =>
    let w : ℝ := 1 / ((n : ℝ) + 2)
    let t : ℝ := (1 - w) * x + w * m
    let s : ℝ := (1 - w) * (y : ℝ) + w * (1 / 4)
    ((t : AddCircle (1 : ℝ)), ⟨s, by
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hw0 : 0 < w := by dsimp only [w]; positivity
      have hw1 : w ≤ 1 / 2 := by
        dsimp only [w]
        rw [one_div, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [s]
      constructor <;> nlinarith⟩)
  refine ⟨seq, fun n => ?_, ?_⟩
  · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hw0 : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hw1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht0 : a < (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m := by nlinarith
    have ht1 : (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m < b := by nlinarith
    have hs0 : 0 < (1 - 1 / ((n : ℝ) + 2)) * (y : ℝ) + (1 / ((n : ℝ) + 2)) * (1 / 4) := by
      nlinarith
    have hs1 : (1 - 1 / ((n : ℝ) + 2)) * (y : ℝ) + (1 / ((n : ℝ) + 2)) * (1 / 4) < 1 / 2 := by
      nlinarith
    have hfr : Int.fract ((1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m) =
        (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    simp only [mem_ofPred_eq, seq, lt_min_iff, gMap_coe, hatPer, hat_pos_iff hab,
      hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hfr]
    exact ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩
  · have hzero := tendsto_inv_add_two
    have ht_lim : Tendsto (fun n : ℕ =>
        (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * x + (1 / ((n : ℝ) + 2)) * m)
          atTop (𝓝 ((1 - 0) * x + 0 * m)) :=
        ((tendsto_const_nhds.sub hzero).mul_const x).add (hzero.mul_const m)
      simpa using h1
    have hs_lim : Tendsto (fun n : ℕ =>
        (1 - 1 / ((n : ℝ) + 2)) * (y : ℝ) + (1 / ((n : ℝ) + 2)) * (1 / 4)) atTop (𝓝 (y : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ =>
            (1 - 1 / ((n : ℝ) + 2)) * (y : ℝ) + (1 / ((n : ℝ) + 2)) * (1 / 4))
          atTop (𝓝 ((1 - 0) * (y : ℝ) + 0 * (1 / 4))) :=
        ((tendsto_const_nhds.sub hzero).mul_const (y : ℝ)).add (hzero.mul_const (1 / 4))
      simpa using h1
    exact Tendsto.prodMk_nhds (continuous_quotient_mk'.continuousAt.tendsto.comp ht_lim)
      (tendsto_subtype_rng.2 hs_lim)

private lemma D0_subset_closure_V0 : D0 ⊆ closure V0 :=
  D_subset_closure_V (a := 0) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num)

private lemma D1_subset_closure_V1 : D1 ⊆ closure V1 :=
  D_subset_closure_V (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)

private lemma D2_subset_closure_V2 : D2 ⊆ closure V2 :=
  D_subset_closure_V (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)

private lemma disjoint_V0_V1 : Disjoint V0 V1 := by
  rw [Set.disjoint_left]
  rintro ⟨z, y⟩ hp0 hp1
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V0, V1, mem_ofPred_eq, h0, h1, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 3),
    hat_pos_iff (by norm_num : (1 / 3 : ℝ) < 2 / 3)] at hp0 hp1
  linarith [hp0.1.2, hp1.1.1]

private lemma disjoint_V0_V2 : Disjoint V0 V2 := by
  rw [Set.disjoint_left]
  rintro ⟨z, y⟩ hp0 hp2
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V0, V2, mem_ofPred_eq, h0, h2, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (0 : ℝ) < 1 / 3),
    hat_pos_iff (by norm_num : (2 / 3 : ℝ) < 1)] at hp0 hp2
  linarith [hp0.1.2, hp2.1.1]

private lemma disjoint_V1_V2 : Disjoint V1 V2 := by
  rw [Set.disjoint_left]
  rintro ⟨z, y⟩ hp1 hp2
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  simp only [V1, V2, mem_ofPred_eq, h1, h2, lt_min_iff, gMap_coe, hatPer,
    hat_pos_iff (by norm_num : (1 / 3 : ℝ) < 2 / 3),
    hat_pos_iff (by norm_num : (2 / 3 : ℝ) < 1)] at hp1 hp2
  linarith [hp1.1.2, hp2.1.1]

private lemma fRaw_eq_on_D0 {p : AddCircle (1 : ℝ) × unitInterval} (hp : p ∈ D0) :
    fRaw p = pMap (1 / 8) (h0 p) := by
  rcases p with ⟨z, y⟩
  rcases hp with ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, _⟩
  have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨hx1, by linarith⟩
  have hz1 : h1 ((x : AddCircle (1 : ℝ)), y) = 0 := by
    unfold h1
    rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) hx2,
      min_eq_left (hat_nonneg _ _ _)]
  have hz2 : h2 ((x : AddCircle (1 : ℝ)), y) = 0 := by
    unfold h2
    rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_le (by norm_num : (2 / 3 : ℝ) < 1) (by linarith),
      min_eq_left (hat_nonneg _ _ _)]
  simp [fRaw, hz1, hz2, pMap_zero]

private lemma fRaw_eq_on_D1 {p : AddCircle (1 : ℝ) × unitInterval} (hp : p ∈ D1) :
    fRaw p = pMap (1 / 4) (h1 p) := by
  rcases p with ⟨z, y⟩
  rcases hp with ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, _⟩
  have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have hz0 : h0 ((x : AddCircle (1 : ℝ)), y) = 0 := by
    unfold h0
    rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 3) hx1,
      min_eq_left (hat_nonneg _ _ _)]
  have hz2 : h2 ((x : AddCircle (1 : ℝ)), y) = 0 := by
    unfold h2
    rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_le (by norm_num : (2 / 3 : ℝ) < 1) hx2,
      min_eq_left (hat_nonneg _ _ _)]
  simp [fRaw, hz0, hz2, pMap_zero]

private lemma fRaw_eq_on_D2 {p : AddCircle (1 : ℝ) × unitInterval} (hp : p ∈ D2) :
    fRaw p = pMap (3 / 8) (h2 p) := by
  rcases p with ⟨z, y⟩
  rcases hp with ⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, _⟩
  by_cases h1eq : x = 1
  · subst h1eq
    have hfr : Int.fract (1 : ℝ) = 0 := by simp
    have hz0 : h0 (((1 : ℝ) : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h0
      rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_le (by norm_num : (0 : ℝ) < 1 / 3) le_rfl,
        min_eq_left (hat_nonneg _ _ _)]
    have hz1 : h1 (((1 : ℝ) : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h1
      rw [gMap_coe, hatPer, hfr,
        hat_eq_zero_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num),
        min_eq_left (hat_nonneg _ _ _)]
    have hz2 : h2 (((1 : ℝ) : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h2
      rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_le (by norm_num : (2 / 3 : ℝ) < 1) (by norm_num),
        min_eq_left (hat_nonneg _ _ _)]
    simp [fRaw, hz0, hz1, hz2, pMap_zero]
  · have hxlt : x < 1 := lt_of_le_of_ne hx2 h1eq
    have hfr : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith, hxlt⟩
    have hz0 : h0 ((x : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h0
      rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 3) (by linarith),
        min_eq_left (hat_nonneg _ _ _)]
    have hz1 : h1 ((x : AddCircle (1 : ℝ)), y) = 0 := by
      unfold h1
      rw [gMap_coe, hatPer, hfr, hat_eq_zero_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3) hx1,
        min_eq_left (hat_nonneg _ _ _)]
    simp [fRaw, hz0, hz1, pMap_zero]

private lemma fRaw_pos_iff (p : AddCircle (1 : ℝ) × unitInterval) :
    0 < fRaw p ↔ p ∈ V0 ∪ V1 ∪ V2 := by
  constructor
  · intro hpos
    by_contra hnot
    simp only [mem_union, V0, V1, V2, mem_ofPred_eq, not_or, not_lt] at hnot
    have hz0 : h0 p = 0 := le_antisymm hnot.1.1 (h0_mem_Icc p).1
    have hz1 : h1 p = 0 := le_antisymm hnot.1.2 (h1_mem_Icc p).1
    have hz2 : h2 p = 0 := le_antisymm hnot.2 (h2_mem_Icc p).1
    simp [fRaw, hz0, hz1, hz2, pMap_zero] at hpos
  · rintro ((hp | hp) | hp)
    · rw [fRaw_eq_on_D0 (V0_subset_D0 hp)]
      exact pMap_pos_of_pos (by norm_num) (by norm_num) hp
    · rw [fRaw_eq_on_D1 (V1_subset_D1 hp)]
      exact pMap_pos_of_pos (by norm_num) (by norm_num) hp
    · rw [fRaw_eq_on_D2 (V2_subset_D2 hp)]
      exact pMap_pos_of_pos (by norm_num) (by norm_num) hp

private lemma connected_subset_triple_union {X : Type*} [TopologicalSpace X]
    {S U₀ U₁ U₂ : Set X} (hS : IsConnected S)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h01 : Disjoint U₀ U₁) (h02 : Disjoint U₀ U₂) (h12 : Disjoint U₁ U₂)
    (hsub : S ⊆ U₀ ∪ U₁ ∪ U₂) : S ⊆ U₀ ∨ S ⊆ U₁ ∨ S ⊆ U₂ := by
  have h1 : S ⊆ U₀ ∪ (U₁ ∪ U₂) := by simpa [union_assoc] using hsub
  rcases hS.isPreconnected.subset_or_subset hU₀ (hU₁.union hU₂)
      (disjoint_union_right.2 ⟨h01, h02⟩) h1 with hS0 | hS12
  · left; exact hS0
  · right
    exact hS.isPreconnected.subset_or_subset hU₁ hU₂ h12 hS12

private noncomputable def sec0 (t : ℝ) : AddCircle (1 : ℝ) × unitInterval :=
  (((t / 6 : ℝ) : AddCircle (1 : ℝ)), ⟨1 / 4, by norm_num⟩)

private noncomputable def sec1 (t : ℝ) : AddCircle (1 : ℝ) × unitInterval :=
  (((1 / 3 + t / 6 : ℝ) : AddCircle (1 : ℝ)), ⟨1 / 4, by norm_num⟩)

private noncomputable def sec2 (t : ℝ) : AddCircle (1 : ℝ) × unitInterval :=
  (((2 / 3 + t / 6 : ℝ) : AddCircle (1 : ℝ)), ⟨1 / 4, by norm_num⟩)

private lemma sec0_prop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sec0 t ∈ D0 ∧ h0 (sec0 t) = t := by
  have hhaty : hat 0 (1 / 2) (1 / 4) = 1 := by unfold hat; norm_num
  have hfr : Int.fract (t / 6) = t / 6 :=
    Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨⟨t / 6, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, by dsimp [sec0]; norm_num⟩, ?_⟩
  simp only [h0, sec0, gMap_coe, hatPer, hfr, hhaty]
  have hht : hat 0 (1 / 3) (t / 6) = t := by
    unfold hat
    rw [show 2 * (t / 6 - 0) / (1 / 3 - 0) = t by ring,
      show 2 * (1 / 3 - t / 6) / (1 / 3 - 0) = 2 - t by ring,
      min_eq_left (by linarith [ht.2]), max_eq_right ht.1]
  rw [hht, min_eq_left ht.2]

private lemma sec1_prop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sec1 t ∈ D1 ∧ h1 (sec1 t) = t := by
  have hhaty : hat 0 (1 / 2) (1 / 4) = 1 := by unfold hat; norm_num
  have hfr : Int.fract (1 / 3 + t / 6) = 1 / 3 + t / 6 :=
    Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨⟨1 / 3 + t / 6, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩,
    by dsimp [sec1]; norm_num⟩, ?_⟩
  simp only [h1, sec1, gMap_coe, hatPer, hfr, hhaty]
  have hht : hat (1 / 3) (2 / 3) (1 / 3 + t / 6) = t := by
    unfold hat
    rw [show 2 * (1 / 3 + t / 6 - 1 / 3) / (2 / 3 - 1 / 3) = t by ring,
      show 2 * (2 / 3 - (1 / 3 + t / 6)) / (2 / 3 - 1 / 3) = 2 - t by ring,
      min_eq_left (by linarith [ht.2]), max_eq_right ht.1]
  rw [hht, min_eq_left ht.2]

private lemma sec2_prop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sec2 t ∈ D2 ∧ h2 (sec2 t) = t := by
  have hhaty : hat 0 (1 / 2) (1 / 4) = 1 := by unfold hat; norm_num
  have hfr : Int.fract (2 / 3 + t / 6) = 2 / 3 + t / 6 :=
    Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨⟨2 / 3 + t / 6, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩,
    by dsimp [sec2]; norm_num⟩, ?_⟩
  simp only [h2, sec2, gMap_coe, hatPer, hfr, hhaty]
  have hht : hat (2 / 3) 1 (2 / 3 + t / 6) = t := by
    unfold hat
    rw [show 2 * (2 / 3 + t / 6 - 2 / 3) / (1 - 2 / 3) = t by ring,
      show 2 * (1 - (2 / 3 + t / 6)) / (1 - 2 / 3) = 2 - t by ring,
      min_eq_left (by linarith [ht.2]), max_eq_right ht.1]
  rw [hht, min_eq_left ht.2]

private lemma fCyl_surjective : Function.Surjective fCyl := by
  intro y
  have hy : (y : ℝ) ∈ Icc (0 : ℝ) 1 := y.2
  have hcont : ContinuousOn (pMap (1 / 8)) (Icc 0 1) := (continuous_pMap _).continuousOn
  have hmem : (y : ℝ) ∈ Icc (pMap (1 / 8) 0) (pMap (1 / 8) 1) := by
    rw [pMap_zero, pMap_one]; exact hy
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hp := sec0_prop ht
  refine ⟨sec0 t, Subtype.ext ?_⟩
  change fRaw (sec0 t) = (y : ℝ)
  rw [fRaw_eq_on_D0 hp.1, hp.2, hpt]

private lemma fCyl_const_nbhd :
    ∃ U : Set (AddCircle (1 : ℝ) × unitInterval), IsOpen U ∧
      (Set.univ ×ˢ ({(1 : unitInterval)} : Set unitInterval)) ⊆ U ∧
      ∃ c : unitInterval, ∀ p ∈ U, fCyl p = c := by
  refine ⟨{p | (1 / 2 : ℝ) < (p.2 : ℝ)},
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd), ?_,
    ⟨0, by norm_num⟩, fun p hp => Subtype.ext ?_⟩
  · rintro ⟨z, y⟩ ⟨_, hy⟩
    rw [mem_singleton_iff] at hy
    subst hy
    show (1 / 2 : ℝ) < 1
    norm_num
  · change fRaw p = 0
    have hhat : hat 0 (1 / 2) (p.2 : ℝ) = 0 :=
      hat_eq_zero_of_ge (by norm_num : (0 : ℝ) < 1 / 2) (le_of_lt hp)
    have hz0 : h0 p = 0 := by
      unfold h0; rw [hhat, min_eq_right (gMap_nonneg _ _ p.1)]
    have hz1 : h1 p = 0 := by
      unfold h1; rw [hhat, min_eq_right (gMap_nonneg _ _ p.1)]
    have hz2 : h2 p = 0 := by
      unfold h2; rw [hhat, min_eq_right (gMap_nonneg _ _ p.1)]
    simp [fRaw, hz0, hz1, hz2, pMap_zero]

private lemma r_maps_D_aux
    {r : AddCircle (1 : ℝ) × unitInterval → AddCircle (1 : ℝ) × unitInterval}
    (hr : Continuous r) (hraw : ∀ p, fRaw (r p) = fRaw p)
    {D V : Set (AddCircle (1 : ℝ) × unitInterval)}
    {h : AddCircle (1 : ℝ) × unitInterval → ℝ}
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hV : IsConnected V) (hDcl : D ⊆ closure V) (hVpos : ∀ p ∈ V, 0 < fRaw p)
    (hDf : ∀ p ∈ D, fRaw p = pMap u (h p))
    (sec : ℝ → AddCircle (1 : ℝ) × unitInterval) (hsec_cont : Continuous sec)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, sec t ∈ D ∧ h (sec t) = t) :
    (u = 1 / 8 → ∀ p ∈ D, r p ∈ D0) ∧
    (u = 1 / 4 → ∀ p ∈ D, r p ∈ D1) ∧
    (u = 3 / 8 → ∀ p ∈ D, r p ∈ D2) := by
  have hcases : r '' V ⊆ V0 ∨ r '' V ⊆ V1 ∨ r '' V ⊆ V2 := by
    refine connected_subset_triple_union (hV.image r hr.continuousOn)
      isOpen_V0 isOpen_V1 isOpen_V2 disjoint_V0_V1 disjoint_V0_V2 disjoint_V1_V2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← fRaw_pos_iff, hraw p]
    exact hVpos p hp
  have hclose : ∀ {D' V' : Set (AddCircle (1 : ℝ) × unitInterval)},
      IsClosed D' → V' ⊆ D' → r '' V ⊆ V' → ∀ p ∈ D, r p ∈ D' := by
    intro D' V' hD'cl hV'sub hsub p hp
    have h1 : r '' closure V ⊆ closure (r '' V) := image_closure_subset_closure_image hr
    have h2 : closure (r '' V) ⊆ D' := closure_minimal (hsub.trans hV'sub) hD'cl
    exact h2 (h1 ⟨p, hDcl hp, rfl⟩)
  rcases hcases with hsub0 | hsub1 | hsub2
  · have hD0' := hclose isClosed_D0 V0_subset_D0 hsub0
    have heq : u = 1 / 8 := by
      apply pMap_eq_of_comp hu0 hu1 (by norm_num) (by norm_num)
        (fun t => h0 (r (sec t)))
        (continuous_h0.comp (hr.comp hsec_cont)).continuousOn
        (fun t _ => h0_mem_Icc _)
      intro t ht
      rw [← fRaw_eq_on_D0 (hD0' (sec t) (hsec t ht).1), hraw (sec t),
        hDf (sec t) (hsec t ht).1, (hsec t ht).2]
    exact ⟨fun _ => hD0', fun h => by linarith, fun h => by linarith⟩
  · have hD1' := hclose isClosed_D1 V1_subset_D1 hsub1
    have heq : u = 1 / 4 := by
      apply pMap_eq_of_comp hu0 hu1 (by norm_num) (by norm_num)
        (fun t => h1 (r (sec t)))
        (continuous_h1.comp (hr.comp hsec_cont)).continuousOn
        (fun t _ => h1_mem_Icc _)
      intro t ht
      rw [← fRaw_eq_on_D1 (hD1' (sec t) (hsec t ht).1), hraw (sec t),
        hDf (sec t) (hsec t ht).1, (hsec t ht).2]
    exact ⟨fun h => by linarith, fun _ => hD1', fun h => by linarith⟩
  · have hD2' := hclose isClosed_D2 V2_subset_D2 hsub2
    have heq : u = 3 / 8 := by
      apply pMap_eq_of_comp hu0 hu1 (by norm_num) (by norm_num)
        (fun t => h2 (r (sec t)))
        (continuous_h2.comp (hr.comp hsec_cont)).continuousOn
        (fun t _ => h2_mem_Icc _)
      intro t ht
      rw [← fRaw_eq_on_D2 (hD2' (sec t) (hsec t ht).1), hraw (sec t),
        hDf (sec t) (hsec t ht).1, (hsec t ht).2]
    exact ⟨fun h => by linarith, fun h => by linarith, fun _ => hD2'⟩

private lemma r_maps_D {r : AddCircle (1 : ℝ) × unitInterval → AddCircle (1 : ℝ) × unitInterval}
    (hr : Continuous r) (hfr : fCyl ∘ r = fCyl) :
    (∀ p ∈ D0, r p ∈ D0) ∧ (∀ p ∈ D1, r p ∈ D1) ∧ (∀ p ∈ D2, r p ∈ D2) := by
  have hraw : ∀ p, fRaw (r p) = fRaw p := fun p => congrArg Subtype.val (congrFun hfr p)
  refine ⟨?_, ?_, ?_⟩
  · exact (r_maps_D_aux hr hraw (by norm_num) (by norm_num) isConnected_V0 D0_subset_closure_V0
      (fun p hp => (fRaw_pos_iff p).2 (Or.inl (Or.inl hp))) (fun p hp => fRaw_eq_on_D0 hp)
      sec0 (Continuous.prodMk (continuous_quotient_mk'.comp (by fun_prop)) continuous_const)
      (fun _ ht => sec0_prop ht)).1 rfl
  · exact (r_maps_D_aux hr hraw (by norm_num) (by norm_num) isConnected_V1 D1_subset_closure_V1
      (fun p hp => (fRaw_pos_iff p).2 (Or.inl (Or.inr hp))) (fun p hp => fRaw_eq_on_D1 hp)
      sec1 (Continuous.prodMk (continuous_quotient_mk'.comp (by fun_prop)) continuous_const)
      (fun _ ht => sec1_prop ht)).2.1 rfl
  · exact (r_maps_D_aux hr hraw (by norm_num) (by norm_num) isConnected_V2 D2_subset_closure_V2
      (fun p hp => (fRaw_pos_iff p).2 (Or.inr hp)) (fun p hp => fRaw_eq_on_D2 hp)
      sec2 (Continuous.prodMk (continuous_quotient_mk'.comp (by fun_prop)) continuous_const)
      (fun _ ht => sec2_prop ht)).2.2 rfl

private lemma coe_addCircle_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    linarith

private lemma coe_mem_A_iff {a b x : ℝ} :
    ((x : ℝ) : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc a b ↔
      ∃ m : ℤ, x - (m : ℝ) ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, hEq⟩
    obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff t x).1 hEq
    refine ⟨-k, ?_⟩
    have : x - ((-k : ℤ) : ℝ) = t := by push_cast; linarith
    rwa [this]
  · rintro ⟨m, hm⟩
    refine ⟨x - (m : ℝ), hm, ?_⟩
    rw [coe_addCircle_eq_iff]
    exact ⟨-m, by push_cast; ring⟩

private lemma stay_in_interval {γ : ℝ → ℝ} {a b c d : ℝ}
    (hcont : ContinuousOn γ (Icc c d))
    (hgap : b - a < 1)
    (hγc : γ c ∈ Icc a b)
    (hmem : ∀ t ∈ Icc c d, ((γ t : ℝ) : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc a b) :
    ∀ t ∈ Icc c d, γ t ∈ Icc a b := by
  intro t ht
  let midL : ℝ := (b - 1 + a) / 2
  let midR : ℝ := (b + a + 1) / 2
  have hmidL_def : midL = (b - 1 + a) / 2 := rfl
  have hmidR_def : midR = (b + a + 1) / 2 := rfl
  have hmissL : ∀ s ∈ Icc c d, γ s ≠ midL := by
    intro s hs hEq
    obtain ⟨m, hm1, hm2⟩ := coe_mem_A_iff.1 (hmem s hs)
    rw [hEq, hmidL_def] at hm1 hm2
    have hm_lt : (m : ℝ) < 0 := by linarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
    have h1 : m < 0 := by exact_mod_cast hm_lt
    have h2 : -1 < m := by exact_mod_cast hm_gt
    omega
  have hmissR : ∀ s ∈ Icc c d, γ s ≠ midR := by
    intro s hs hEq
    obtain ⟨m, hm1, hm2⟩ := coe_mem_A_iff.1 (hmem s hs)
    rw [hEq, hmidR_def] at hm1 hm2
    have hm_lt : (m : ℝ) < 1 := by linarith
    have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith
    have h1 : m < 1 := by exact_mod_cast hm_lt
    have h2 : 0 < m := by exact_mod_cast hm_gt
    omega
  have hgtL : midL < γ t := by
    by_contra hle
    push Not at hle
    have hsub : Icc c t ⊆ Icc c d := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
    have hmid : midL ∈ Icc (γ t) (γ c) := ⟨hle, by linarith [hγc.1, hmidL_def]⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub) hmid
    exact hmissL s (hsub hs) hgs
  have hltR : γ t < midR := by
    by_contra hge
    push Not at hge
    have hsub : Icc c t ⊆ Icc c d := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
    have hmid : midR ∈ Icc (γ c) (γ t) := ⟨by linarith [hγc.2, hmidR_def], hge⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) hmid
    exact hmissR s (hsub hs) hgs
  obtain ⟨m, hm1, hm2⟩ := coe_mem_A_iff.1 (hmem t ht)
  have hm_lt : (m : ℝ) < 1 := by linarith [hmidR_def]
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [hmidL_def]
  have h1 : m < 1 := by exact_mod_cast hm_lt
  have h2 : -1 < m := by exact_mod_cast hm_gt
  have hm0 : m = 0 := by omega
  subst hm0
  simpa using And.intro hm1 hm2

private lemma no_r_on_addCircle :
    ¬ ∃ r : AddCircle (1 : ℝ) × unitInterval → AddCircle (1 : ℝ) × unitInterval,
        Continuous r ∧
        (∃ q : AddCircle (1 : ℝ) × unitInterval, ∀ z : AddCircle (1 : ℝ), r (z, 1) = q) ∧
        fCyl ∘ r = fCyl := by
  rintro ⟨r, hr, ⟨q, hq⟩, hfr⟩
  obtain ⟨hD0, hD1, hD2⟩ := r_maps_D hr hfr
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H : C(unitInterval × unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun st => (r (((st.2 : ℝ) : AddCircle (1 : ℝ)),
        ⟨1 - 3 / 4 * (st.1 : ℝ), by
          have hs0 := st.1.2.1; have hs1 := st.1.2.2; constructor <;> linarith⟩)).1,
      continuous_fst.comp (hr.comp (Continuous.prodMk
        (continuous_quotient_mk'.comp (continuous_subtype_val.comp continuous_snd))
        ((continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst))).subtype_mk fun st => by
            have hs0 := st.1.2.1; have hs1 := st.1.2.2
            show 1 - 3 / 4 * (st.1 : ℝ) ∈ unitInterval
            constructor <;> linarith)))⟩
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep q.1
  let f0 : C(unitInterval, ℝ) := ContinuousMap.const unitInterval c₀
  have hH0 : ∀ t : unitInterval, H (0, t) = ((f0 t : ℝ) : AddCircle (1 : ℝ)) := by
    intro t
    have h1 : (⟨1 - 3 / 4 * ((0 : unitInterval) : ℝ), by
        have hs0 := (0 : unitInterval).2.1; have hs1 := (0 : unitInterval).2.2
        constructor <;> linarith⟩ : unitInterval) = 1 := by
      ext; simp
    change (r (((t : ℝ) : AddCircle (1 : ℝ)), _)).1 = (c₀ : AddCircle (1 : ℝ))
    rw [h1, hq]
    exact hc₀.symm
  let Htilde : C(unitInterval × unitInterval, ℝ) := cov.liftHomotopy H f0 hH0
  have hdiff_int : ∀ s : unitInterval, ∃ k : ℤ, Htilde (s, 1) - Htilde (s, 0) = (k : ℝ) := by
    intro s
    have h1 : ((Htilde (s, 1) : ℝ) : AddCircle (1 : ℝ)) = H (s, 1) :=
      congrFun (cov.liftHomotopy_lifts H f0 hH0) (s, 1)
    have h0' : ((Htilde (s, 0) : ℝ) : AddCircle (1 : ℝ)) = H (s, 0) :=
      congrFun (cov.liftHomotopy_lifts H f0 hH0) (s, 0)
    have hH10 : H (s, 1) = H (s, 0) := by
      dsimp only [H, ContinuousMap.coe_mk]
      have h10 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
        (coe_addCircle_eq_iff 1 0).2 ⟨1, by norm_num⟩
      simp [h10]
    exact (coe_addCircle_eq_iff _ _).1 (by rw [h1, h0', hH10])
  have hdiff_zero : Htilde (1, 1) - Htilde (1, 0) = 0 := by
    let δ : unitInterval → ℝ := fun s => Htilde (s, 1) - Htilde (s, 0)
    have hδ_cont : Continuous δ :=
      (Htilde.continuous.comp (Continuous.prodMk continuous_id continuous_const)).sub
        (Htilde.continuous.comp (Continuous.prodMk continuous_id continuous_const))
    have hδ0 : δ 0 = 0 := by
      change cov.liftHomotopy H f0 hH0 (0, 1) - cov.liftHomotopy H f0 hH0 (0, 0) = 0
      rw [cov.liftHomotopy_zero, cov.liftHomotopy_zero]
      simp [f0]
    by_contra hne
    have hne' : δ 1 ≠ 0 := hne
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hhalf : (-1 / 2 : ℝ) ∈ Icc (δ 1) (δ 0) := by
        obtain ⟨k, hk⟩ := hdiff_int 1
        have hk_lt : k < 0 := by
          have : (k : ℝ) < 0 := by linarith [hk]
          exact_mod_cast this
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        exact ⟨by linarith [hk], by linarith [hδ0]⟩
      have hconn : IsConnected (δ '' Set.univ) :=
        (isConnected_univ (α := unitInterval)).image δ hδ_cont.continuousOn
      have hsub : Icc (δ 1) (δ 0) ⊆ δ '' Set.univ :=
        hconn.Icc_subset ⟨1, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩
      obtain ⟨s, _, hs⟩ := hsub hhalf
      obtain ⟨k, hk⟩ := hdiff_int s
      have hk_eq : (k : ℝ) = -1 / 2 := by linarith
      have h2k_r : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; linarith
      have h2k : 2 * k = -1 := by exact_mod_cast h2k_r
      omega
    · have hhalf : (1 / 2 : ℝ) ∈ Icc (δ 0) (δ 1) := by
        obtain ⟨k, hk⟩ := hdiff_int 1
        have hk_gt : 0 < k := by
          have : (0 : ℝ) < (k : ℝ) := by linarith [hk]
          exact_mod_cast this
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        exact ⟨by linarith [hδ0], by linarith [hk]⟩
      have hconn : IsConnected (δ '' Set.univ) :=
        (isConnected_univ (α := unitInterval)).image δ hδ_cont.continuousOn
      have hsub : Icc (δ 0) (δ 1) ⊆ δ '' Set.univ :=
        hconn.Icc_subset ⟨0, mem_univ _, rfl⟩ ⟨1, mem_univ _, rfl⟩
      obtain ⟨s, _, hs⟩ := hsub hhalf
      obtain ⟨k, hk⟩ := hdiff_int s
      have hk_eq : (k : ℝ) = 1 / 2 := by linarith
      have h2k_r : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
      have h2k : 2 * k = 1 := by exact_mod_cast h2k_r
      omega
  let γ0 : ℝ → ℝ := fun t => Htilde (1, ⟨max 0 (min 1 t), by
    constructor <;> [exact le_max_left _ _; exact max_le (by norm_num) (min_le_left _ _)]⟩)
  have hγ0_cont : Continuous γ0 :=
    Htilde.continuous.comp (Continuous.prodMk continuous_const
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  have hγ0_lifts : ∀ t ∈ Icc (0 : ℝ) 1,
      ((γ0 t : ℝ) : AddCircle (1 : ℝ)) =
        (r ((t : AddCircle (1 : ℝ)), ⟨1 / 4, by norm_num⟩)).1 := by
    intro t ht
    have hcl : (⟨max 0 (min 1 t), by
        constructor <;> [exact le_max_left _ _; exact max_le (by norm_num) (min_le_left _ _)]⟩ :
        unitInterval) = ⟨t, ht⟩ := by
      ext; simp [min_eq_right ht.2, max_eq_right ht.1]
    have hlift : ((Htilde (1, ⟨t, ht⟩) : ℝ) : AddCircle (1 : ℝ)) = H (1, ⟨t, ht⟩) :=
      congrFun (cov.liftHomotopy_lifts H f0 hH0) (1, ⟨t, ht⟩)
    have h14 : (⟨1 - 3 / 4 * ((1 : unitInterval) : ℝ), by
        have hs0 := (1 : unitInterval).2.1; have hs1 := (1 : unitInterval).2.2
        constructor <;> linarith⟩ : unitInterval) = ⟨1 / 4, by norm_num⟩ := by
      ext; norm_num
    change ((Htilde (1, _) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hcl, hlift]
    change (r ((t : AddCircle (1 : ℝ)), _)).1 = _
    rw [h14]
  have hγ0_at0 : ((γ0 0 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    have hL := hγ0_lifts 0 ⟨le_rfl, zero_le_one⟩
    have hp0 : (((0 : ℝ) : AddCircle (1 : ℝ)), (⟨1 / 4, by norm_num⟩ : unitInterval)) ∈ D0 :=
      ⟨⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩, by norm_num⟩
    have hp2 : (((0 : ℝ) : AddCircle (1 : ℝ)), (⟨1 / 4, by norm_num⟩ : unitInterval)) ∈ D2 :=
      ⟨⟨1, ⟨by norm_num, le_rfl⟩, (coe_addCircle_eq_iff 1 0).2 ⟨1, by norm_num⟩⟩, by norm_num⟩
    have hr0 := (hD0 _ hp0).1
    have hr2 := (hD2 _ hp2).1
    rw [← hL] at hr0 hr2
    obtain ⟨m0, hm0a, hm0b⟩ := coe_mem_A_iff.1 hr0
    obtain ⟨m2, hm2a, hm2b⟩ := coe_mem_A_iff.1 hr2
    have hm02 : m0 - m2 = 1 := by
      have hgt : 0 < m0 - m2 := by
        have : (0 : ℝ) < ((m0 - m2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hle : m0 - m2 ≤ 1 := by
        have : ((m0 - m2 : ℤ) : ℝ) ≤ 1 := by push_cast; linarith
        exact_mod_cast this
      omega
    have hγeq : γ0 0 = (m0 : ℝ) := by
      have : (m0 : ℝ) = (m2 : ℝ) + 1 := by exact_mod_cast (by omega : m0 = m2 + 1)
      linarith
    rw [coe_addCircle_eq_iff]
    exact ⟨m0, by linarith⟩
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, γ0 0 = (k : ℝ) := by
    obtain ⟨k, hk⟩ := (coe_addCircle_eq_iff _ _).1 hγ0_at0
    exact ⟨k, by linarith⟩
  let γ : ℝ → ℝ := fun t => γ0 t - (k0 : ℝ)
  have hγ_cont : Continuous γ := hγ0_cont.sub continuous_const
  have hγ_coe : ∀ t, ((γ t : ℝ) : AddCircle (1 : ℝ)) = ((γ0 t : ℝ) : AddCircle (1 : ℝ)) := by
    intro t
    rw [coe_addCircle_eq_iff]
    exact ⟨-k0, by push_cast; dsimp only [γ]; ring⟩
  have hγ_zero : γ 0 = 0 := by simp [γ, hk0]
  have hγ_one : γ 1 = 0 := by
    have h01 : γ0 1 = γ0 0 := by
      have h0e : (⟨max 0 (min 1 (0 : ℝ)), by norm_num⟩ : unitInterval) = 0 := by ext; norm_num
      have h1e : (⟨max 0 (min 1 (1 : ℝ)), by norm_num⟩ : unitInterval) = 1 := by ext; norm_num
      change Htilde (1, _) = Htilde (1, _)
      rw [h1e, h0e]
      linarith [hdiff_zero]
    simp [γ, h01, hk0]
  have hγ_A0 : ∀ t ∈ Icc (0 : ℝ) (1 / 3), γ t ∈ Icc (0 : ℝ) (1 / 3) := by
    apply stay_in_interval hγ_cont.continuousOn (by norm_num)
      (by rw [hγ_zero]; exact ⟨le_rfl, by norm_num⟩)
    intro t ht
    rw [hγ_coe t, hγ0_lifts t ⟨ht.1, by linarith [ht.2]⟩]
    exact (hD0 _ ⟨⟨t, ht, rfl⟩, by norm_num⟩).1
  have hγ_13 : γ (1 / 3) = 1 / 3 := by
    have hmem0 := hγ_A0 (1 / 3) ⟨by norm_num, le_rfl⟩
    have hmem1 : ((γ (1 / 3) : ℝ) : AddCircle (1 : ℝ)) ∈ A1 := by
      rw [hγ_coe, hγ0_lifts (1 / 3) ⟨by norm_num, by norm_num⟩]
      exact (hD1 _ ⟨⟨1 / 3, ⟨le_rfl, by norm_num⟩, rfl⟩, by norm_num⟩).1
    obtain ⟨m, hm1, hm2⟩ := coe_mem_A_iff.1 hmem1
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [hmem0.1]
    have hm_le : (m : ℝ) ≤ 0 := by linarith [hmem0.2]
    have h1 : -1 < m := by exact_mod_cast hm_gt
    have h2 : m ≤ 0 := by exact_mod_cast hm_le
    have hm0 : m = 0 := by omega
    subst hm0
    linarith [hmem0.2, hm1]
  have hγ_A1 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), γ t ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    apply stay_in_interval hγ_cont.continuousOn (by norm_num)
      (by rw [hγ_13]; exact ⟨le_rfl, by norm_num⟩)
    intro t ht
    rw [hγ_coe t, hγ0_lifts t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact (hD1 _ ⟨⟨t, ht, rfl⟩, by norm_num⟩).1
  have hγ_23 : γ (2 / 3) = 2 / 3 := by
    have hmem1 := hγ_A1 (2 / 3) ⟨by norm_num, le_rfl⟩
    have hmem2 : ((γ (2 / 3) : ℝ) : AddCircle (1 : ℝ)) ∈ A2 := by
      rw [hγ_coe, hγ0_lifts (2 / 3) ⟨by norm_num, by norm_num⟩]
      exact (hD2 _ ⟨⟨2 / 3, ⟨le_rfl, by norm_num⟩, rfl⟩, by norm_num⟩).1
    obtain ⟨m, hm1, hm2⟩ := coe_mem_A_iff.1 hmem2
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [hmem1.1]
    have hm_le : (m : ℝ) ≤ 0 := by linarith [hmem1.2]
    have h1 : -1 < m := by exact_mod_cast hm_gt
    have h2 : m ≤ 0 := by exact_mod_cast hm_le
    have hm0 : m = 0 := by omega
    subst hm0
    linarith [hmem1.2, hm1]
  have hγ_A2 : ∀ t ∈ Icc (2 / 3 : ℝ) 1, γ t ∈ Icc (2 / 3 : ℝ) 1 := by
    apply stay_in_interval hγ_cont.continuousOn (by norm_num)
      (by rw [hγ_23]; exact ⟨le_rfl, by norm_num⟩)
    intro t ht
    rw [hγ_coe t, hγ0_lifts t ⟨by linarith [ht.1], ht.2⟩]
    exact (hD2 _ ⟨⟨t, ht, rfl⟩, by norm_num⟩).1
  have hγ_one_ge : (2 / 3 : ℝ) ≤ γ 1 := (hγ_A2 1 ⟨by norm_num, le_rfl⟩).1
  linarith [hγ_one, hγ_one_ge]

end OMA.P_mo_430767

theorem OMA.solution : type_of% @OMA.S_mo_430767.main := by
  intro hall
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let eC : AddCircle (1 : ℝ) × unitInterval ≃ₜ Circle × unitInterval :=
    e.prodCongr (Homeomorph.refl unitInterval)
  let f : Circle × unitInterval → unitInterval := OMA.P_mo_430767.fCyl ∘ eC.symm
  have hf_cont : Continuous f := OMA.P_mo_430767.continuous_fCyl.comp eC.symm.continuous
  have hf_surj : Function.Surjective f := OMA.P_mo_430767.fCyl_surjective.comp eC.symm.surjective
  have hf_nbhd : ∃ U : Set (Circle × unitInterval), IsOpen U ∧
      (Set.univ ×ˢ ({(1 : unitInterval)} : Set unitInterval)) ⊆ U ∧
      ∃ c : unitInterval, ∀ p ∈ U, f p = c := by
    obtain ⟨U₀, hU₀_open, hU₀_sub, c, hc⟩ := OMA.P_mo_430767.fCyl_const_nbhd
    refine ⟨eC.symm ⁻¹' U₀, hU₀_open.preimage eC.symm.continuous, ?_, c,
      fun p hp => hc (eC.symm p) hp⟩
    rintro ⟨z, y⟩ ⟨_, hy⟩
    exact hU₀_sub ⟨Set.mem_univ _, hy⟩
  obtain ⟨r, hr_cont, ⟨q, hq⟩, hfr⟩ := hall f hf_cont hf_surj hf_nbhd
  apply OMA.P_mo_430767.no_r_on_addCircle
  refine ⟨eC.symm ∘ r ∘ eC, eC.symm.continuous.comp (hr_cont.comp eC.continuous),
    ⟨eC.symm q, fun z => ?_⟩, ?_⟩
  · change eC.symm (r (e z, 1)) = eC.symm q
    rw [hq (e z)]
  · funext p
    change f (r (eC p)) = OMA.P_mo_430767.fCyl p
    have := congrFun hfr (eC p)
    simpa [f] using this
