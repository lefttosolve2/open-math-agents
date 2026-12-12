import OMAReductions.R_arxiv_2610_01216_R1_H2_R1

-- Step arxiv-2610.01216.R1.H2.R1.H2
-- Affine lines over F_3^d (3^d >= 100000): construct a regular-Morley shape matrix on the
-- (3^d * (3^d - 1) / 6) affine lines of (Fin d -> ZMod 3) with no reflection symmetries,
-- using sum-zero 3-subsets, MorleyProjectors.exists_projectors, MorleySpectral.assemble, and IVT.

namespace MorleyAffineH2

open Matrix BigOperators Finset Set Filter OMA.S_arxiv_2610_01216
open scoped Topology

section CubicInverse

private noncomputable def gCubic (t : ℝ) : ℝ := (3 * t - t ^ 3) / 2

private lemma gCubic_strictAntiOn : StrictAntiOn gCubic (Icc (1 : ℝ) 2) := by
  intro t1 ht1 t2 ht2 hlt
  unfold gCubic
  have hdiff : (3 * t1 - t1 ^ 3) / 2 - (3 * t2 - t2 ^ 3) / 2 =
      (t2 - t1) * (t1 ^ 2 + t1 * t2 + t2 ^ 2 - 3) / 2 := by ring
  have hpos1 : 0 < t2 - t1 := sub_pos.mpr hlt
  have hpos2 : 0 < t1 ^ 2 + t1 * t2 + t2 ^ 2 - 3 := by
    have h1 : 1 ≤ t1 := ht1.1
    have h2 : 1 < t2 := lt_of_le_of_lt h1 hlt
    nlinarith
  have hpos : 0 < (t2 - t1) * (t1 ^ 2 + t1 * t2 + t2 ^ 2 - 3) / 2 := by positivity
  linarith

private lemma gCubic_one : gCubic 1 = 1 := by unfold gCubic; norm_num
private lemma gCubic_two : gCubic 2 = -1 := by unfold gCubic; norm_num

private lemma gCubic_continuous : Continuous gCubic := by
  unfold gCubic; fun_prop

private lemma exists_gCubic_inv {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (1 : ℝ) 2, gCubic t = u := by
  have hmem : u ∈ Icc (gCubic 2) (gCubic 1) := by
    rw [gCubic_two, gCubic_one]; exact hu
  exact intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) gCubic_continuous.continuousOn hmem

private noncomputable def gInv (u : ℝ) : ℝ :=
  if hu : u ∈ Icc (-1 : ℝ) 1 then (exists_gCubic_inv hu).choose else 1

private lemma gInv_mem {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : gInv u ∈ Icc (1 : ℝ) 2 := by
  simp only [gInv, dif_pos hu]
  exact (exists_gCubic_inv hu).choose_spec.1

private lemma gCubic_gInv {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : gCubic (gInv u) = u := by
  simp only [gInv, dif_pos hu]
  exact (exists_gCubic_inv hu).choose_spec.2

private lemma gInv_gCubic {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) : gInv (gCubic t) = t := by
  have hmem : gCubic t ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [← gCubic_two]
      exact gCubic_strictAntiOn.antitoneOn ht (by norm_num) ht.2
    · rw [← gCubic_one]
      exact gCubic_strictAntiOn.antitoneOn (by norm_num) ht ht.1
  exact gCubic_strictAntiOn.injOn (gInv_mem hmem) ht (gCubic_gInv hmem)

private lemma gInv_lt_iff {u1 u2 : ℝ} (h1 : u1 ∈ Icc (-1 : ℝ) 1) (h2 : u2 ∈ Icc (-1 : ℝ) 1) :
    gInv u1 < gInv u2 ↔ u2 < u1 := by
  constructor
  · intro hlt
    have := gCubic_strictAntiOn (gInv_mem h1) (gInv_mem h2) hlt
    rwa [gCubic_gInv h1, gCubic_gInv h2] at this
  · intro hlt
    by_contra hge
    push Not at hge
    have := gCubic_strictAntiOn.antitoneOn (gInv_mem h2) (gInv_mem h1) hge
    rw [gCubic_gInv h1, gCubic_gInv h2] at this
    linarith

private lemma gInv_mem_Ioo {u : ℝ} (hlo : -1 < u) (hhi : u < 1) : gInv u ∈ Ioo (1 : ℝ) 2 := by
  have hu : u ∈ Icc (-1 : ℝ) 1 := ⟨hlo.le, hhi.le⟩
  have h1 : gInv 1 < gInv u := (gInv_lt_iff (by norm_num) hu).mpr hhi
  have h2 : gInv u < gInv (-1) := (gInv_lt_iff hu (by norm_num)).mpr hlo
  rw [← gCubic_one, gInv_gCubic (by norm_num)] at h1
  rw [← gCubic_two, gInv_gCubic (by norm_num)] at h2
  exact ⟨h1, h2⟩

private lemma continuousOn_gInv : ContinuousOn gInv (Icc (-1 : ℝ) 1) := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let y := gInv u
  have hy : y ∈ Icc (1 : ℝ) 2 := gInv_mem hu
  have hlo_ex : ∃ δ1 > 0, ∀ u' ∈ Icc (-1 : ℝ) 1, u' < u + δ1 → y - ε < gInv u' := by
    by_cases hy1 : y = 1
    · refine ⟨1, zero_lt_one, fun u' hu' _ => ?_⟩
      have := (gInv_mem hu').1
      linarith
    · have hy1' : 1 < y := lt_of_le_of_ne hy.1 (Ne.symm hy1)
      let y1 := max 1 (y - ε / 2)
      have hy1_mem : y1 ∈ Icc (1 : ℝ) 2 := ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hy.2])⟩
      have hy1_lt : y1 < y := max_lt hy1' (by linarith)
      have hu_lt : u < gCubic y1 := by
        rw [← gCubic_gInv hu]; exact gCubic_strictAntiOn hy1_mem hy hy1_lt
      refine ⟨gCubic y1 - u, sub_pos.mpr hu_lt, fun u' hu' hup => ?_⟩
      have hgt : gInv (gCubic y1) < gInv u' := by
        have hgy1_mem : gCubic y1 ∈ Icc (-1 : ℝ) 1 := by
          constructor
          · rw [← gCubic_two]; exact gCubic_strictAntiOn.antitoneOn hy1_mem (by norm_num) hy1_mem.2
          · rw [← gCubic_one]; exact gCubic_strictAntiOn.antitoneOn (by norm_num) hy1_mem hy1_mem.1
        exact (gInv_lt_iff hgy1_mem hu').mpr (by linarith)
      rw [gInv_gCubic hy1_mem] at hgt
      have : y - ε / 2 ≤ y1 := le_max_right _ _
      linarith
  have hhi_ex : ∃ δ2 > 0, ∀ u' ∈ Icc (-1 : ℝ) 1, u - δ2 < u' → gInv u' < y + ε := by
    by_cases hy2 : y = 2
    · refine ⟨1, zero_lt_one, fun u' hu' _ => ?_⟩
      have := (gInv_mem hu').2
      linarith
    · have hy2' : y < 2 := lt_of_le_of_ne hy.2 hy2
      let y2 := min 2 (y + ε / 2)
      have hy2_mem : y2 ∈ Icc (1 : ℝ) 2 := ⟨le_min (by norm_num) (by linarith [hy.1]), min_le_left _ _⟩
      have hy_lt : y < y2 := lt_min hy2' (by linarith)
      have hlt_u : gCubic y2 < u := by
        rw [← gCubic_gInv hu]; exact gCubic_strictAntiOn hy hy2_mem hy_lt
      refine ⟨u - gCubic y2, sub_pos.mpr hlt_u, fun u' hu' hlo => ?_⟩
      have hlt : gInv u' < gInv (gCubic y2) := by
        have hgy2_mem : gCubic y2 ∈ Icc (-1 : ℝ) 1 := by
          constructor
          · rw [← gCubic_two]; exact gCubic_strictAntiOn.antitoneOn hy2_mem (by norm_num) hy2_mem.2
          · rw [← gCubic_one]; exact gCubic_strictAntiOn.antitoneOn (by norm_num) hy2_mem hy2_mem.1
        exact (gInv_lt_iff hu' hgy2_mem).mpr (by linarith)
      rw [gInv_gCubic hy2_mem] at hlt
      have : y2 ≤ y + ε / 2 := min_le_right _ _
      linarith
  obtain ⟨δ1, hδ1, h1⟩ := hlo_ex
  obtain ⟨δ2, hδ2, h2⟩ := hhi_ex
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun u' hu' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [abs_lt] at hdist ⊢
  have hd1 : u' < u + δ1 := by linarith [min_le_left δ1 δ2]
  have hd2 : u - δ2 < u' := by linarith [min_le_right δ1 δ2]
  exact ⟨by linarith [h1 u' hu' hd1], by linarith [h2 u' hu' hd2]⟩

end CubicInverse

section AffineRoot

private noncomputable def affineUhi (qr : ℝ) : ℝ :=
  let D1 : ℝ := 3 * (qr - 3) / 2
  let D2 : ℝ := (qr - 3) * (qr - 7) / 6
  (D2 - 2) / (3 * D2 + 2 * D1)

private noncomputable def affineU2 (qr u1 : ℝ) : ℝ :=
  -(1 + (3 * (qr - 3) / 2) * u1) / ((qr - 3) * (qr - 7) / 6)

private noncomputable def affineF (qr u1 : ℝ) : ℝ :=
  let r : ℝ := (qr - 1) / 2
  let u2 := affineU2 qr u1
  let x := gInv u1
  let y := gInv u2
  let k1 := (1 - y) + (r - 4) * (x - y)
  let k2 := (1 - y) - 3 * (x - y)
  let h1 := (1 - u2) + (r - 4) * (u1 - u2)
  let h2 := (1 - u2) - 3 * (u1 - u2)
  h1 * k2 ^ 2 - h2 * k1 ^ 2

private lemma affine_u_lo_lt_hi {qr : ℝ} (hq100 : (100000 : ℝ) ≤ qr) :
    (5 : ℝ) / 27 < affineUhi qr := by
  unfold affineUhi
  dsimp only
  have hden : 0 < 3 * ((qr - 3) * (qr - 7) / 6) + 2 * (3 * (qr - 3) / 2) := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 27) hden]
  nlinarith

private lemma affine_u_hi_lt_third {qr : ℝ} (hq100 : (100000 : ℝ) ≤ qr) :
    affineUhi qr < 1 / 3 := by
  unfold affineUhi
  dsimp only
  have hden : 0 < 3 * ((qr - 3) * (qr - 7) / 6) + 2 * (3 * (qr - 3) / 2) := by nlinarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma affine_u1_range {qr u1 : ℝ} (hq100 : (100000 : ℝ) ≤ qr)
    (hu1 : u1 ∈ Icc ((5 : ℝ) / 27) (affineUhi qr)) :
    u1 ∈ Ioo (-1 : ℝ) 1 := by
  have h3 := affine_u_hi_lt_third hq100
  exact ⟨by linarith [hu1.1], by linarith [hu1.2]⟩

private lemma affine_u2_range {qr u1 : ℝ} (hq100 : (100000 : ℝ) ≤ qr)
    (hu1 : u1 ∈ Icc ((5 : ℝ) / 27) (affineUhi qr)) :
    affineU2 qr u1 ∈ Ioo (-(1 : ℝ) / 100) 0 := by
  have hD2_pos : 0 < (qr - 3) * (qr - 7) / 6 := by nlinarith
  have hu1_pos : 0 < u1 := by linarith [hu1.1]
  have hu1_lt : u1 < 1 / 3 := lt_of_le_of_lt hu1.2 (affine_u_hi_lt_third hq100)
  unfold affineU2
  constructor
  · rw [lt_div_iff₀ hD2_pos]
    nlinarith
  · exact div_neg_of_neg_of_pos (by nlinarith) hD2_pos

private lemma affineF_cont {qr : ℝ} (hq100 : (100000 : ℝ) ≤ qr) :
    ContinuousOn (affineF qr) (Icc ((5 : ℝ) / 27) (affineUhi qr)) := by
  let S := Icc ((5 : ℝ) / 27) (affineUhi qr)
  have hu2_cont : ContinuousOn (affineU2 qr) S := by
    unfold affineU2; fun_prop
  have hx_cont : ContinuousOn gInv S :=
    continuousOn_gInv.mono fun u hu => by
      have h := affine_u1_range hq100 hu; exact ⟨h.1.le, h.2.le⟩
  have hy_cont : ContinuousOn (fun u => gInv (affineU2 qr u)) S :=
    continuousOn_gInv.comp hu2_cont fun u hu => by
      have h := affine_u2_range hq100 hu
      exact ⟨(by norm_num : (-1 : ℝ) ≤ -(1 : ℝ) / 100).trans h.1.le, h.2.le.trans zero_le_one⟩
  unfold affineF
  dsimp only
  fun_prop

private lemma affineF_hi_pos {qr : ℝ} (hq100 : (100000 : ℝ) ≤ qr) :
    0 < affineF qr (affineUhi qr) := by
  let u_hi := affineUhi qr
  have hu_lo_lt_hi := affine_u_lo_lt_hi hq100
  have hu_hi_lt_third := affine_u_hi_lt_third hq100
  have hu_hi_mem : u_hi ∈ Icc ((5 : ℝ) / 27) u_hi := ⟨hu_lo_lt_hi.le, le_refl _⟩
  have hu2_m := affine_u2_range hq100 hu_hi_mem
  have hD2_pos : 0 < (qr - 3) * (qr - 7) / 6 := by nlinarith
  have hden_pos : 0 < 3 * ((qr - 3) * (qr - 7) / 6) + 2 * (3 * (qr - 3) / 2) := by nlinarith
  have hh2_zero : (1 - affineU2 qr u_hi) - 3 * (u_hi - affineU2 qr u_hi) = 0 := by
    let D1 : ℝ := 3 * (qr - 3) / 2
    let D2 : ℝ := (qr - 3) * (qr - 7) / 6
    have hu2_mul : D2 * affineU2 qr u_hi = -(1 + D1 * u_hi) := by
      dsimp only [affineU2, D1, D2]
      exact mul_div_cancel₀ _ hD2_pos.ne'
    have huhi_mul : (3 * D2 + 2 * D1) * u_hi = D2 - 2 := by
      dsimp only [u_hi, affineUhi, D1, D2]
      exact mul_div_cancel₀ _ hden_pos.ne'
    have hprod : D2 * ((1 - affineU2 qr u_hi) - 3 * (u_hi - affineU2 qr u_hi)) = 0 := by
      have h1 : D2 * ((1 - affineU2 qr u_hi) - 3 * (u_hi - affineU2 qr u_hi)) =
          D2 + 2 * (D2 * affineU2 qr u_hi) - 3 * D2 * u_hi := by ring
      rw [h1, hu2_mul]
      linarith only [huhi_mul]
    exact (mul_eq_zero.mp hprod).resolve_left hD2_pos.ne'
  have hh1_pos : 0 < (1 - affineU2 qr u_hi) + ((qr - 1) / 2 - 4) * (u_hi - affineU2 qr u_hi) := by
    have hu1_pos : 0 < u_hi := by linarith
    nlinarith [hu2_m.2]
  have hx_gt : (8 : ℝ) / 5 < gInv u_hi := by
    have hg : gCubic (8 / 5) = 44 / 125 := by unfold gCubic; norm_num
    have hu1m := affine_u1_range hq100 hu_hi_mem
    have hlt := (gInv_lt_iff (by norm_num : (44 : ℝ) / 125 ∈ Set.Icc (-1) 1)
      ⟨hu1m.1.le, hu1m.2.le⟩).mpr (by linarith)
    rwa [← hg, gInv_gCubic (by norm_num)] at hlt
  have hy_lt : gInv (affineU2 qr u_hi) < (9 : ℝ) / 5 := by
    have hg : gCubic (9 / 5) < -(1 : ℝ) / 100 := by unfold gCubic; norm_num
    have hm : gCubic (9 / 5) ∈ Set.Icc (-1 : ℝ) 1 := by unfold gCubic; norm_num
    have hu2_cc : affineU2 qr u_hi ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ -(1 : ℝ) / 100).trans hu2_m.1.le, hu2_m.2.le.trans zero_le_one⟩
    have hlt := (gInv_lt_iff hu2_cc hm).mpr (hg.trans hu2_m.1)
    rwa [gInv_gCubic (by norm_num)] at hlt
  have hk2_neg : (1 - gInv (affineU2 qr u_hi)) - 3 * (gInv u_hi - gInv (affineU2 qr u_hi)) < 0 := by
    linarith
  have hk2_sq_pos : 0 < ((1 - gInv (affineU2 qr u_hi)) - 3 * (gInv u_hi - gInv (affineU2 qr u_hi))) ^ 2 :=
    sq_pos_of_neg hk2_neg
  unfold affineF
  dsimp only
  rw [hh2_zero, zero_mul, sub_zero]
  exact mul_pos hh1_pos hk2_sq_pos

private lemma affineF_lo_neg {qr : ℝ} (hq100 : (100000 : ℝ) ≤ qr) :
    affineF qr ((5 : ℝ) / 27) < 0 := by
  let r : ℝ := (qr - 1) / 2
  have hr4 : (49995 : ℝ) ≤ r - 4 := by dsimp only [r]; linarith
  let u_lo : ℝ := 5 / 27
  have hu_lo_lt_hi := affine_u_lo_lt_hi hq100
  have hu_lo_mem : u_lo ∈ Icc u_lo (affineUhi qr) := ⟨le_refl _, hu_lo_lt_hi.le⟩
  have hx_lo : gInv u_lo = 5 / 3 := by
    have hg : gCubic (5 / 3) = u_lo := by unfold gCubic; dsimp only [u_lo]; norm_num
    rw [← hg, gInv_gCubic (by norm_num)]
  set u2 := affineU2 qr u_lo
  set y := gInv u2
  have hu2_m : u2 ∈ Ioo (-(1 : ℝ) / 100) 0 := affine_u2_range hq100 hu_lo_mem
  have hu2_cc : u2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) ≤ -(1 : ℝ) / 100).trans hu2_m.1.le, hu2_m.2.le.trans zero_le_one⟩
  have hy_gt : (173 : ℝ) / 100 < y := by
    have hg : (0 : ℝ) < gCubic (173 / 100) := by unfold gCubic; norm_num
    have hm : gCubic (173 / 100) ∈ Set.Icc (-1 : ℝ) 1 := by unfold gCubic; norm_num
    have hlt := (gInv_lt_iff hm hu2_cc).mpr (hu2_m.2.trans hg)
    rwa [gInv_gCubic (by norm_num)] at hlt
  have hy_lt : y < (7 : ℝ) / 4 := by
    have hg : gCubic (7 / 4) < -(1 : ℝ) / 100 := by unfold gCubic; norm_num
    have hm : gCubic (7 / 4) ∈ Set.Icc (-1 : ℝ) 1 := by unfold gCubic; norm_num
    have hlt := (gInv_lt_iff hu2_cc hm).mpr (hg.trans hu2_m.1)
    rwa [gInv_gCubic (by norm_num)] at hlt
  let h1 := (1 - u2) + (r - 4) * (u_lo - u2)
  let h2 := (1 - u2) - 3 * (u_lo - u2)
  let k1 := (1 - y) + (r - 4) * (5 / 3 - y)
  let k2 := (1 - y) - 3 * (5 / 3 - y)
  have hh1_pos : 0 < h1 := by dsimp only [h1, u_lo]; nlinarith [hu2_m.2]
  have hh1_lt : h1 < r - 4 := by dsimp only [h1, u_lo]; nlinarith [hu2_m.1]
  have hh2_gt : (1 : ℝ) / 3 < h2 := by dsimp only [h2, u_lo]; linarith [hu2_m.1]
  have hk1_lt : k1 < -((r - 4) / 20) := by dsimp only [k1]; nlinarith
  have hk1_sq : (r - 4) ^ 2 / 400 < k1 ^ 2 := by nlinarith
  have hk2_sq : k2 ^ 2 < 1 := by dsimp only [k2]; nlinarith
  have hcomp : h1 * k2 ^ 2 < h2 * k1 ^ 2 := by
    have hL : h1 * k2 ^ 2 < r - 4 := by
      calc h1 * k2 ^ 2 ≤ h1 * 1 := mul_le_mul_of_nonneg_left hk2_sq.le hh1_pos.le
        _ < r - 4 := by linarith only [hh1_lt]
    have hR : (r - 4) ^ 2 / 1200 < h2 * k1 ^ 2 := by
      calc (r - 4) ^ 2 / 1200 = (1 / 3) * ((r - 4) ^ 2 / 400) := by ring
        _ < h2 * k1 ^ 2 := mul_lt_mul'' hh2_gt hk1_sq (by norm_num) (by positivity)
    have hmid : r - 4 < (r - 4) ^ 2 / 1200 := by
      have h1200 : (1200 : ℝ) < r - 4 := by linarith only [hr4]
      nlinarith only [h1200]
    exact hL.trans (hmid.trans hR)
  have hltF : h1 * k2 ^ 2 - h2 * k1 ^ 2 < 0 := sub_neg.mpr hcomp
  change ((1 - u2) + (r - 4) * (u_lo - u2)) * ((1 - y) - 3 * (gInv u_lo - y)) ^ 2 -
    ((1 - u2) - 3 * (u_lo - u2)) * ((1 - y) + (r - 4) * (gInv u_lo - y)) ^ 2 < 0
  rw [hx_lo]
  exact hltF

/-- Existence of the affine-line family parameters `(x, y)` for all `q >= 100000`. -/
private lemma exists_affine_params (q : ℕ) (hq : 100000 ≤ q) :
    let qr : ℝ := (q : ℝ)
    let r : ℝ := (qr - 1) / 2
    let D1 : ℝ := 3 * (qr - 3) / 2
    let D2 : ℝ := (qr - 3) * (qr - 7) / 6
    ∃ x y scale : ℝ,
      1 < x ∧ x < y ∧ y < 2 ∧ 0 < scale ∧
      let u1 := gCubic x
      let u2 := gCubic y
      let k1 := (1 - y) + (r - 4) * (x - y)
      let k2 := (1 - y) - 3 * (x - y)
      let h1 := (1 - u2) + (r - 4) * (u1 - u2)
      let h2 := (1 - u2) - 3 * (u1 - u2)
      1 + D1 * u1 + D2 * u2 = 0 ∧
      0 < h1 ∧ 0 < h2 ∧
      h1 = scale * k1 ^ 2 ∧ h2 = scale * k2 ^ 2 := by
  intro qr r D1 D2
  have hq100 : (100000 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq
  have hr4 : (49995 : ℝ) ≤ r - 4 := by dsimp only [r]; linarith only [hq100]
  have hD1_pos : 0 < D1 := by dsimp only [D1]; linarith only [hq100]
  have hD2_pos : 0 < D2 := by dsimp only [D2]; nlinarith only [hq100]
  have hden_pos : 0 < 3 * D2 + 2 * D1 := by linarith only [hD1_pos, hD2_pos]
  let u_lo : ℝ := 5 / 27
  let u_hi : ℝ := affineUhi qr
  have hu_lo_lt_hi : u_lo < u_hi := affine_u_lo_lt_hi hq100
  have hF_cont := affineF_cont hq100
  have hF_hi_pos := affineF_hi_pos hq100
  have hF_lo_neg := affineF_lo_neg hq100
  have h0_mem : (0 : ℝ) ∈ Icc (affineF qr u_lo) (affineF qr u_hi) := ⟨hF_lo_neg.le, hF_hi_pos.le⟩
  obtain ⟨u1, hu1_mem, hFu1⟩ := intermediate_value_Icc hu_lo_lt_hi.le hF_cont h0_mem
  have hu1_lt_hi : u1 < u_hi := by
    by_contra hge
    have heq : u1 = u_hi := le_antisymm hu1_mem.2 (not_lt.mp hge)
    rw [heq] at hFu1
    exact hF_hi_pos.ne' hFu1
  let u2 := affineU2 qr u1
  let x := gInv u1
  let y := gInv u2
  have hu1_ioo : u1 ∈ Ioo (-1 : ℝ) 1 := affine_u1_range hq100 hu1_mem
  have hu2_ioo : u2 ∈ Ioo (-(1 : ℝ) / 100) 0 := affine_u2_range hq100 hu1_mem
  have hu1_cc : u1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu1_ioo.1.le, hu1_ioo.2.le⟩
  have hu2_cc : u2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) ≤ -(1 : ℝ) / 100).trans hu2_ioo.1.le, hu2_ioo.2.le.trans zero_le_one⟩
  have hx_ioo : x ∈ Ioo (1 : ℝ) 2 := gInv_mem_Ioo hu1_ioo.1 hu1_ioo.2
  have hy_ioo : y ∈ Ioo (1 : ℝ) 2 :=
    gInv_mem_Ioo (lt_trans (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 100) hu2_ioo.1)
      (hu2_ioo.2.trans zero_lt_one)
  have hu1_pos : 0 < u1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5 / 27) hu1_mem.1
  have hxy : x < y := (gInv_lt_iff hu1_cc hu2_cc).mpr (hu2_ioo.2.trans hu1_pos)
  have hgx : gCubic x = u1 := gCubic_gInv hu1_cc
  have hgy : gCubic y = u2 := gCubic_gInv hu2_cc
  have hsum0 : 1 + D1 * u1 + D2 * u2 = 0 := by
    have hmul : D2 * u2 = -(1 + D1 * u1) := by
      dsimp only [u2, affineU2, D1, D2]
      exact mul_div_cancel₀ _ hD2_pos.ne'
    linarith only [hmul]
  let k1 := (1 - y) + (r - 4) * (x - y)
  let k2 := (1 - y) - 3 * (x - y)
  let h1 := (1 - u2) + (r - 4) * (u1 - u2)
  let h2 := (1 - u2) - 3 * (u1 - u2)
  have hh1_pos : 0 < h1 := by
    dsimp only [h1]
    have h1a : 0 < 1 - u2 := by linarith only [hu2_ioo.2]
    have h1b : 0 < (r - 4) * (u1 - u2) :=
      mul_pos (by linarith only [hr4]) (by linarith only [hu1_pos, hu2_ioo.2])
    linarith only [h1a, h1b]
  have hh2_pos : 0 < h2 := by
    dsimp only [u_hi, affineUhi] at hu1_lt_hi
    have hlin : u1 * (3 * D2 + 2 * D1) < D2 - 2 := (lt_div_iff₀ hden_pos).mp hu1_lt_hi
    have hmul : D2 * u2 = -(1 + D1 * u1) := by
      dsimp only [u2, affineU2, D1, D2]
      exact mul_div_cancel₀ _ hD2_pos.ne'
    have hDh2 : 0 < D2 * h2 := by
      have h1' : D2 * h2 = D2 + 2 * (D2 * u2) - 3 * D2 * u1 := by dsimp only [h2]; ring
      rw [h1', hmul]
      linarith only [hlin]
    exact pos_of_mul_pos_right hDh2 hD2_pos.le
  have hk1_neg : k1 < 0 := by
    dsimp only [k1]
    have h1a : 1 - y < 0 := by linarith only [hy_ioo.1]
    have h1b : (r - 4) * (x - y) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hr4]) (sub_neg.mpr hxy)
    linarith only [h1a, h1b]
  have hk1_sq_pos : 0 < k1 ^ 2 := sq_pos_of_neg hk1_neg
  let scale : ℝ := h1 / k1 ^ 2
  have hscale_pos : 0 < scale := div_pos hh1_pos hk1_sq_pos
  have hcross : h1 * k2 ^ 2 = h2 * k1 ^ 2 := sub_eq_zero.mp hFu1
  refine ⟨x, y, scale, hx_ioo.1, hxy, hy_ioo.2, hscale_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hgx, hgy]
  · rw [hgx, hgy]; exact hh1_pos
  · rw [hgx, hgy]; exact hh2_pos
  · rw [hgx, hgy]; exact (div_mul_cancel₀ h1 hk1_sq_pos.ne').symm
  · rw [hgx, hgy]
    dsimp only [scale]
    rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ h2 hk1_sq_pos.ne']

end AffineRoot

section AffineLines

private abbrev Vec (d : ℕ) := Fin d → ZMod 3

private lemma zmod3_neg_add_eq_left (a b : ZMod 3) (h : -(a + b) = a) : a = b := by
  revert a b h; decide

private lemma zmod3_neg_add_eq_right (a b : ZMod 3) (h : -(a + b) = b) : a = b := by
  revert a b h; decide

private lemma vec_neg_add_ne_left {d : ℕ} {p q : Vec d} (hpq : p ≠ q) : -(p + q) ≠ p := by
  intro h
  apply hpq
  funext i
  exact zmod3_neg_add_eq_left (p i) (q i) (congrFun h i)

private lemma vec_neg_add_ne_right {d : ℕ} {p q : Vec d} (hpq : p ≠ q) : -(p + q) ≠ q := by
  intro h
  apply hpq
  funext i
  exact zmod3_neg_add_eq_right (p i) (q i) (congrFun h i)

private abbrev Line (d : ℕ) := {S : Finset (Vec d) // S.card = 3 ∧ ∑ x ∈ S, x = 0}

private noncomputable def mkLine {d : ℕ} (p q : Vec d) (hpq : p ≠ q) : Line d :=
  ⟨{p, q, -(p + q)}, by
    classical
    have h1 : -(p + q) ≠ p := vec_neg_add_ne_left hpq
    have h2 : -(p + q) ≠ q := vec_neg_add_ne_right hpq
    have hp_not : p ∉ ({q, -(p + q)} : Finset (Vec d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpq, h1.symm⟩
    rw [Finset.card_insert_of_notMem hp_not, Finset.card_pair h2.symm], by
    classical
    have h1 : -(p + q) ≠ p := vec_neg_add_ne_left hpq
    have h2 : -(p + q) ≠ q := vec_neg_add_ne_right hpq
    have hp_not : p ∉ ({q, -(p + q)} : Finset (Vec d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpq, h1.symm⟩
    rw [Finset.sum_insert hp_not, Finset.sum_pair h2.symm]
    abel⟩

private lemma line_eq_mkLine {d : ℕ} {L : Line d} {p q : Vec d}
    (hp : p ∈ L.1) (hq : q ∈ L.1) (hpq : p ≠ q) : L = mkLine p q hpq := by
  classical
  have hq' : q ∈ L.1.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hc1 : (L.1.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, L.2.1]
  have hc2 : ((L.1.erase p).erase q).card = 1 := by rw [Finset.card_erase_of_mem hq', hc1]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc2
  have hr_mem : r ∈ (L.1.erase p).erase q := by rw [hr]; exact Finset.mem_singleton_self r
  have hrq : r ≠ q := (Finset.mem_erase.mp hr_mem).1
  have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
  have hL_eq : L.1 = {p, q, r} := by
    rw [← Finset.insert_erase hp, ← Finset.insert_erase hq', hr]
  have hp_not : p ∉ ({q, r} : Finset (Vec d)) := by simp [hpq, hrp.symm]
  have hsum : p + (q + r) = 0 := by
    have h0 := L.2.2
    rw [hL_eq, Finset.sum_insert hp_not, Finset.sum_pair hrq.symm] at h0
    exact h0
  have hr_eq : r = -(p + q) := by
    apply eq_neg_of_add_eq_zero_right
    rw [add_assoc]
    exact hsum
  apply Subtype.ext
  rw [hL_eq, hr_eq]
  rfl

private lemma card_vec (d : ℕ) : Fintype.card (Vec d) = 3 ^ d := by
  simp [Vec]

private lemma card_lines_through (d : ℕ) (p : Vec d) :
    2 * (Finset.univ.filter fun L : Line d => p ∈ L.1).card = 3 ^ d - 1 := by
  classical
  let S : Finset (Line d) := Finset.univ.filter fun L => p ∈ L.1
  have hdisj : (S : Set (Line d)).PairwiseDisjoint (fun L => L.1.erase p) := by
    intro L1 hL1 L2 hL2 hne
    change Disjoint (L1.1.erase p) (L2.1.erase p)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hp1 : p ∈ L1.1 := (Finset.mem_filter.mp hL1).2
    have hp2 : p ∈ L2.1 := (Finset.mem_filter.mp hL2).2
    have hqp : q ≠ p := (Finset.mem_erase.mp hq1).1
    have hq1' : q ∈ L1.1 := (Finset.mem_erase.mp hq1).2
    have hq2' : q ∈ L2.1 := (Finset.mem_erase.mp hq2).2
    exact hne ((line_eq_mkLine hp1 hq1' hqp.symm).trans (line_eq_mkLine hp2 hq2' hqp.symm).symm)
  have hbiu : S.biUnion (fun L => L.1.erase p) = Finset.univ.erase p := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, S,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨_, _, hqp, _⟩; exact hqp
    · intro hqp
      refine ⟨mkLine p q hqp.symm, ?_, hqp, ?_⟩
      · simp [mkLine]
      · simp [mkLine]
  have hcard_eq : (Finset.univ.erase p).card = ∑ L ∈ S, (L.1.erase p).card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hsum2 : ∑ L ∈ S, (L.1.erase p).card = 2 * S.card := by
    have hterm : ∀ L ∈ S, (L.1.erase p).card = 2 := fun L hL => by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hL).2, L.2.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, card_vec] at hcard_eq
  exact hcard_eq.symm

private lemma six_mul_card_line (d : ℕ) :
    6 * Fintype.card (Line d) = 3 ^ d * (3 ^ d - 1) := by
  classical
  have hdouble : 3 * Fintype.card (Line d) =
      ∑ p : Vec d, (Finset.univ.filter fun L : Line d => p ∈ L.1).card := by
    calc 3 * Fintype.card (Line d)
        = ∑ L : Line d, L.1.card := by
            have : ∀ L : Line d, L.1.card = 3 := fun L => L.2.1
            simp [this, mul_comm]
      _ = ∑ L : Line d, ∑ p : Vec d, (if p ∈ L.1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun L _ => ?_
            simp
      _ = ∑ p : Vec d, ∑ L : Line d, (if p ∈ L.1 then 1 else 0) := Finset.sum_comm
      _ = ∑ p : Vec d, (Finset.univ.filter fun L : Line d => p ∈ L.1).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [Finset.sum_boole]
  calc 6 * Fintype.card (Line d)
      = 2 * (3 * Fintype.card (Line d)) := by ring
    _ = 2 * ∑ p : Vec d, (Finset.univ.filter fun L : Line d => p ∈ L.1).card := by rw [hdouble]
    _ = ∑ p : Vec d, 2 * (Finset.univ.filter fun L : Line d => p ∈ L.1).card := by rw [Finset.mul_sum]
    _ = ∑ _p : Vec d, (3 ^ d - 1) := by
          refine Finset.sum_congr rfl fun p _ => card_lines_through d p
    _ = 3 ^ d * (3 ^ d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, card_vec, smul_eq_mul]

private lemma card_line (d : ℕ) :
    Fintype.card (Line d) = 3 ^ d * (3 ^ d - 1) / 6 := by
  have h := six_mul_card_line d
  omega

private theorem affine_H2 : OMA.R_arxiv_2610_01216_R1_H2_R1.H2 := by
  classical
  intro d hd
  let q : ℕ := 3 ^ d
  have hq : 100000 ≤ q := hd
  let m : ℕ := q * (q - 1) / 6
  have hm_six : 6 * m = q * (q - 1) := by
    dsimp only [m, q]
    rw [← card_line d]
    exact six_mul_card_line d
  have hm_pos : 1 ≤ m := by
    have hq1 : 99999 ≤ q - 1 := by omega
    have h1 : 6 ≤ q * (q - 1) := by nlinarith
    omega
  let n : ℕ := m - 1
  have hn1 : n + 1 = m := by omega
  have hcard : Fintype.card (Fin (n + 1)) = Fintype.card (Line d) := by
    rw [Fintype.card_fin, card_line, hn1]
  let e : Fin (n + 1) ≃ Line d := Fintype.equivOfCardEq hcard
  -- Incidence matrix N : (Fin (n + 1)) × Vec d → ℝ
  let N : Matrix (Fin (n + 1)) (Vec d) ℝ := Matrix.of fun i p => if p ∈ (e i).1 then 1 else 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := N * Nᵀ
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun _ _ => (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun _ _ => 1
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if i ≠ j ∧ ((e i).1 ∩ (e j).1).Nonempty then 1 else 0
  let qr : ℝ := (q : ℝ)
  let r : ℝ := (qr - 1) / 2
  have hN_rowsum : ∀ i : Fin (n + 1), ∑ p : Vec d, N i p = 3 := fun i => by
    simp only [N, Matrix.of_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast (e i).2.1
  have hN_colsum : ∀ p : Vec d, ∑ i : Fin (n + 1), N i p = r := fun p => by
    simp only [N, Matrix.of_apply, Finset.sum_boole]
    have hcnt : 2 * (Finset.univ.filter fun i : Fin (n + 1) => p ∈ (e i).1).card = q - 1 := by
      have hbij : (Finset.univ.filter fun i : Fin (n + 1) => p ∈ (e i).1).card =
          (Finset.univ.filter fun L : Line d => p ∈ L.1).card := by
        refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i1 _ i2 _ heq; exact e.injective heq
        · intro L hL
          refine ⟨e.symm L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply L⟩
          simpa using (Finset.mem_filter.mp hL).2
      rw [hbij]
      exact card_lines_through d p
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hcnt
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
    dsimp only [r, qr]
    linarith
  -- Check B = 3 • 1 + A
  have hB_eq : B = (3 : ℝ) • 1 + A := by
    ext i j
    simp only [B, N, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hsum_inter : ∑ p : Vec d, (if p ∈ (e i).1 then (1 : ℝ) else 0) *
        (if p ∈ (e j).1 then (1 : ℝ) else 0) = (((e i).1 ∩ (e j).1).card : ℝ) := by
      have hterm : ∀ p : Vec d, (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if p ∈ (e j).1 then (1 : ℝ) else 0) = if p ∈ (e i).1 ∩ (e j).1 then 1 else 0 := fun p => by
        by_cases h1 : p ∈ (e i).1 <;> by_cases h2 : p ∈ (e j).1 <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_inter]
    by_cases hij : i = j
    · subst hij
      simp [(e i).2.1]
    · simp only [hij, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
      by_cases hne : ((e i).1 ∩ (e j).1).Nonempty
      · rw [if_pos hne]
        have hle1 : ((e i).1 ∩ (e j).1).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q' hq'
          by_contra hpq
          have hpi : p ∈ (e i).1 := (Finset.mem_inter.mp hp).1
          have hpj : p ∈ (e j).1 := (Finset.mem_inter.mp hp).2
          have hqi : q' ∈ (e i).1 := (Finset.mem_inter.mp hq').1
          have hqj : q' ∈ (e j).1 := (Finset.mem_inter.mp hq').2
          have hei : e i = mkLine p q' hpq := line_eq_mkLine hpi hqi hpq
          have hej : e j = mkLine p q' hpq := line_eq_mkLine hpj hqj hpq
          exact hij (e.injective (hei.trans hej.symm))
        have hpos : 0 < ((e i).1 ∩ (e j).1).card := Finset.card_pos.mpr hne
        have : ((e i).1 ∩ (e j).1).card = 1 := by omega
        rw [this, Nat.cast_one]
      · rw [if_neg hne]
        have : ((e i).1 ∩ (e j).1).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        rw [this, Nat.cast_zero]
  -- Check Nᵀ * N = (r - 1) • 1 + J_V
  have hNTN : Nᵀ * N = (r - 1) • 1 + Matrix.of (fun _ _ : Vec d => (1 : ℝ)) := by
    ext p q'
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hpq : p = q'
    · subst hpq
      simp only [ite_true, mul_one]
      have hsq : ∑ i : Fin (n + 1), (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if p ∈ (e i).1 then (1 : ℝ) else 0) = ∑ i : Fin (n + 1), N i p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : p ∈ (e i).1 <;> simp [N, h]
      rw [hsq, hN_colsum p]
      ring
    · simp only [hpq, ite_false, mul_zero, zero_add]
      let L0 : Line d := mkLine p q' hpq
      let i0 : Fin (n + 1) := e.symm L0
      have hterm : ∀ i : Fin (n + 1), (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if q' ∈ (e i).1 then (1 : ℝ) else 0) = if i = i0 then 1 else 0 := fun i => by
        by_cases hi : i = i0
        · subst hi
          have h1 : p ∈ (e i0).1 := by simp [i0, L0, mkLine]
          have h2 : q' ∈ (e i0).1 := by simp [i0, L0, mkLine]
          simp [h1, h2]
        · rw [if_neg hi]
          by_cases h1 : p ∈ (e i).1
          · by_cases h2 : q' ∈ (e i).1
            · exfalso
              have hei : e i = L0 := line_eq_mkLine h1 h2 hpq
              exact hi (e.injective (by rw [hei, e.apply_symm_apply]))
            · simp [h1, h2]
          · simp [h1]
      simp_rw [hterm]
      simp
  -- Verify MorleyProjectors.exists_projectors for B, C with b = r - 1, c = 3 * r
  let b : ℝ := r - 1
  let c : ℝ := 3 * r
  have hcard_real : (Fintype.card (Fin (n + 1)) : ℝ) = qr * (qr - 1) / 6 := by
    rw [Fintype.card_fin, hn1]
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hm_six
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
    dsimp only [qr]
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (n + 1)) : ℝ) := by
    rw [Fintype.card_fin]; positivity
  have hBt : Bᵀ = B := by simp [B, Matrix.transpose_mul]
  have hCt : Cᵀ = C := by ext i j; rfl
  have hCC : C * C = C := by
    ext i j
    simp only [C, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  have hB_rowsum : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), B i j = c := fun i => by
    calc ∑ j : Fin (n + 1), B i j
        = ∑ j : Fin (n + 1), ∑ p : Vec d, N i p * N j p := by
            refine Finset.sum_congr rfl fun j _ => ?_; simp [B, Matrix.mul_apply]
      _ = ∑ p : Vec d, N i p * ∑ j : Fin (n + 1), N j p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ = ∑ p : Vec d, N i p * r := by
            refine Finset.sum_congr rfl fun p _ => by rw [hN_colsum p]
      _ = (∑ p : Vec d, N i p) * r := by rw [← Finset.sum_mul]
      _ = c := by rw [hN_rowsum i]
  have hBC : B * C = c • C := by
    ext i j
    simp only [C, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, hB_rowsum i]
  have hCB : C * B = c • C := by
    have := congrArg Matrix.transpose hBC
    simpa [Matrix.transpose_mul, hBt, hCt] using this
  have hBB : B * B = b • B + (c * (c - b)) • C := by
    have h1 : B * B = N * (Nᵀ * N) * Nᵀ := by
      simp only [B, Matrix.mul_assoc]
    rw [h1, hNTN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hNJN : N * Matrix.of (fun _ _ : Vec d => (1 : ℝ)) * Nᵀ = (c * (c - b)) • C := by
      ext i j
      simp only [C, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hlhs : ∑ p : Vec d, (∑ q' : Vec d, N i q' * 1) * N j p = 9 := by
        simp only [mul_one, hN_rowsum i, ← Finset.mul_sum, hN_rowsum j]
        norm_num
      rw [hlhs, hcard_real]
      have hq100 : (100000 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq
      have hne1 : qr ≠ 0 := by linarith
      have hne2 : qr - 1 ≠ 0 := by linarith
      dsimp only [b, c, r]
      field_simp [hne1, hne2]
      ring
    rw [hNJN]
  have hb_ne : b ≠ 0 := by
    have hq100 : (100000 : ℝ) ≤ qr := by dsimp only [qr]; exact_mod_cast hq
    dsimp only [b, r]; linarith
  obtain ⟨E1, E2, hE1t, hE2t, hE11, hE22, hE12, hEsum, hB_spec⟩ :=
    MorleyProjectors.exists_projectors B C b c hb_ne hBt hCt hCC hBC hCB hBB
  -- Get affine parameters (x, y, scale)
  obtain ⟨x, y, scale, hx1, hxy, hy2, hscale, hsum0, hh1_pos, hh2_pos, hcoef1, hcoef2⟩ :=
    exists_affine_params q hq
  let u1 : ℝ := gCubic x
  let u2 : ℝ := gCubic y
  let K : ShapeMatrix n := (1 - y) • 1 + (x - y) • A + y • J
  have hJ_eq : J = (Fintype.card (Fin (n + 1)) : ℝ) • C := by
    ext i j
    simp only [J, C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (mul_inv_cancel₀ hcard_pos.ne').symm
  have hone_eq : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = C + E1 + E2 := by
    have := congrArg (fun M => C + M) hEsum
    simpa [add_assoc] using this.symm
  have hA_spec : A = (c - 3) • C + (b - 3) • E1 + (-3 : ℝ) • E2 := by
    have hA_eq : A = B - (3 : ℝ) • 1 := by rw [hB_eq]; abel
    rw [hA_eq, hB_spec, hone_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hK_entry : ∀ i j : Fin (n + 1),
      K i j = if i = j then 1 else if ((e i).1 ∩ (e j).1).Nonempty then x else y := fun i j => by
    simp only [K, A, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
      by_cases hne : ((e i).1 ∩ (e j).1).Nonempty
      · rw [if_pos hne, if_pos hne]; ring
      · rw [if_neg hne, if_neg hne]; ring
  have hH_eq : normalGram K = (1 - u2) • 1 + (u1 - u2) • A + u2 • J := by
    ext i j
    simp only [normalGram, hK_entry, A, J, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp [hij]; norm_num
    · simp only [hij, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
      by_cases hne : ((e i).1 ∩ (e j).1).Nonempty
      · rw [if_pos hne, if_pos hne]; dsimp only [u1, gCubic]; ring
      · rw [if_neg hne, if_neg hne]; dsimp only [u2, gCubic]; ring
  let k0 : ℝ := (1 - y) + (x - y) * (c - 3) + y * (Fintype.card (Fin (n + 1)) : ℝ)
  let k1 : ℝ := (1 - y) + (r - 4) * (x - y)
  let k2 : ℝ := (1 - y) - 3 * (x - y)
  let h1 : ℝ := (1 - u2) + (r - 4) * (u1 - u2)
  let h2 : ℝ := (1 - u2) - 3 * (u1 - u2)
  have hK_spec : K = k0 • C + k1 • E1 + k2 • E2 := by
    rw [show K = (1 - y) • 1 + (x - y) • A + y • J from rfl, hone_eq, hA_spec, hJ_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [k0, k1, k2, b]
    ring
  have hH_spec : normalGram K = h1 • E1 + h2 • E2 := by
    rw [hH_eq, hone_eq, hA_spec, hJ_eq]
    have hh0 : (1 - u2) + (u1 - u2) * (c - 3) + u2 * (Fintype.card (Fin (n + 1)) : ℝ) = 0 := by
      rw [hcard_real]
      dsimp only [c, r]
      have : (1 - u2) + (u1 - u2) * (3 * ((qr - 1) / 2) - 3) + u2 * (qr * (qr - 1) / 6) =
          1 + 3 * (qr - 3) / 2 * u1 + (qr - 3) * (qr - 7) / 6 * u2 := by ring
      rw [this]
      exact hsum0
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : (1 - u2) * C i j + (u1 - u2) * ((c - 3) * C i j) +
        u2 * ((Fintype.card (Fin (n + 1)) : ℝ) * C i j) = 0 := by
      calc (1 - u2) * C i j + (u1 - u2) * ((c - 3) * C i j) +
            u2 * ((Fintype.card (Fin (n + 1)) : ℝ) * C i j)
          = ((1 - u2) + (u1 - u2) * (c - 3) + u2 * (Fintype.card (Fin (n + 1)) : ℝ)) * C i j := by ring
        _ = 0 := by rw [hh0, zero_mul]
    dsimp only [h1, h2, b]
    linarith
  obtain ⟨hPSD, hrank, hHone, hHgram⟩ := MorleySpectral.assemble
    hE1t hE2t hE11 hE22 hE12 hEsum hh1_pos hh2_pos hcoef1 hcoef2 hK_spec hH_spec
  -- Assemble HasRegularMorley K ∧ NoReflection K
  refine ⟨K, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hPSD, ?_, ⟨1, fun _ => zero_lt_one, hHone⟩, ?_⟩
    · intro i j
      rw [hK_entry i j, hK_entry j i]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij, Finset.inter_comm]
    · intro i; rw [hK_entry i i, if_pos rfl]
    · intro i j hij
      rw [hK_entry i j, if_neg hij]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    · simpa [Fintype.card_fin] using hrank
    · let d0 : ℝ := Real.sqrt (scale / 4)
      have hd0_pos : 0 < d0 := Real.sqrt_pos.mpr (by positivity)
      refine ⟨fun _ => d0, fun _ => hd0_pos, ?_⟩
      have hcw : centeredWeight (fun _ : Fin (n + 1) => d0) = (d0 ^ 2) • (1 - C) := by
        ext i j
        simp only [centeredWeight, C, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        by_cases hij : i = j <;> simp [hij] <;> ring
      rw [hcw, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.sq_sqrt (by positivity : 0 ≤ scale / 4)]
      have h4 : (4 : ℝ) * (scale / 4) = scale := by ring
      rw [h4]
      exact hHgram
  · -- NoReflection K
    intro i j hij
    have hne_set : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hnot_sub : ¬ (e i).1 ⊆ (e j).1 := fun hsub =>
      hne_set (Finset.eq_of_subset_of_card_le hsub (by rw [(e i).2.1, (e j).2.1]))
    obtain ⟨a, ha_i, ha_notj⟩ := Finset.not_subset.mp hnot_sub
    let Bad : Finset (Vec d) := ((e i).1 ∪ (e j).1) ∪ (e j).1.image (fun p => -(a + p))
    have hBad_card : Bad.card < (Finset.univ : Finset (Vec d)).card := by
      have h1 : Bad.card ≤ ((e i).1 ∪ (e j).1).card + ((e j).1.image (fun p => -(a + p))).card :=
        Finset.card_union_le _ _
      have h2 : ((e i).1 ∪ (e j).1).card ≤ (e i).1.card + (e j).1.card := Finset.card_union_le _ _
      have h3 : ((e j).1.image (fun p => -(a + p))).card ≤ (e j).1.card := Finset.card_image_le
      rw [(e i).2.1, (e j).2.1] at h2
      rw [(e j).2.1] at h3
      rw [Finset.card_univ, card_vec]
      omega
    have hdiff_ne : (Finset.univ \ Bad).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    obtain ⟨c0, hc0⟩ := hdiff_ne
    have hc0_not : c0 ∉ Bad := (Finset.mem_sdiff.mp hc0).2
    have hc0_noti : c0 ∉ (e i).1 := fun h =>
      hc0_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hc0_notj : c0 ∉ (e j).1 := fun h =>
      hc0_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hc0_not3 : -(a + c0) ∉ (e j).1 := fun h => by
      apply hc0_not
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-(a + c0), h, ?_⟩)
      abel
    have hac : a ≠ c0 := fun h => hc0_noti (h ▸ ha_i)
    let W : Line d := mkLine a c0 hac
    let w : Fin (n + 1) := e.symm W
    have hwi : w ≠ i := fun h => hc0_noti (by
      have : (e w).1 = (e i).1 := congrArg (fun z => (e z).1) h
      rw [← this]; simp [w, W, mkLine])
    have hwj : w ≠ j := fun h => hc0_notj (by
      have : (e w).1 = (e j).1 := congrArg (fun z => (e z).1) h
      rw [← this]; simp [w, W, mkLine])
    have hmeet_i : ((e i).1 ∩ (e w).1).Nonempty :=
      ⟨a, Finset.mem_inter.mpr ⟨ha_i, by simp [w, W, mkLine]⟩⟩
    have hdisj_j : ¬ ((e j).1 ∩ (e w).1).Nonempty := by
      rintro ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzj, hzw⟩
      simp only [w, W, e.apply_symm_apply, mkLine, Finset.mem_insert, Finset.mem_singleton] at hzw
      rcases hzw with rfl | rfl | rfl
      · exact ha_notj hzj
      · exact hc0_notj hzj
      · exact hc0_not3 hzj
    refine ⟨w, hwi, hwj, ?_⟩
    rw [hK_entry i w, if_neg hwi.symm, if_pos hmeet_i,
      hK_entry j w, if_neg hwj.symm, if_neg hdisj_j]
    exact hxy.ne

end AffineLines

end MorleyAffineH2

theorem OMA.solution : OMA.R_arxiv_2610_01216_R1_H2_R1.H2 :=
  MorleyAffineH2.affine_H2
