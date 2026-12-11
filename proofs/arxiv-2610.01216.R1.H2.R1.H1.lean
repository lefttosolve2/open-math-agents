import OMAReductions.R_arxiv_2610_01216_R1_H2_R1

-- Step arxiv-2610.01216.R1.H2.R1.H1
-- Tran's Johnson family (Theorem 10.2 of arXiv:2610.01216): for every k >= 9,
-- construct a regular-Morley shape matrix on the (k.choose 2) 2-element subsets of Fin k
-- with no reflection symmetries, using the 2-class association scheme J(k, 2) and IVT.

namespace MorleyJohnsonH1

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

section JohnsonRoot

/-- Polynomial positivity bound for the Johnson family at `x = 17/10`, `k >= 9`. -/
private lemma johnson_poly_bound (kr : ℝ) (hk9 : (9 : ℝ) ≤ kr) :
    let D1 : ℝ := 2 * (kr - 2)
    let D2 : ℝ := (kr - 2) * (kr - 3) / 2
    let u_lo : ℝ := 187 / 2000
    let u2 : ℝ := -(1 + D1 * u_lo) / D2
    let y_lo : ℝ := 1732 / 1000 + (-u2) * (100 / 311)
    let h1 : ℝ := (1 - u2) + (kr - 4) * (u_lo - u2)
    let h2 : ℝ := (1 - u2) - 2 * (u_lo - u2)
    let ak1_lo : ℝ := (kr - 3) * y_lo - (1 + (17 / 10) * (kr - 4))
    let ak2_hi : ℝ := (24 / 10) - y_lo
    h1 * ak2_hi ^ 2 < h2 * ak1_lo ^ 2 := by
  intro D1 D2 u_lo u2 y_lo h1 h2 ak1_lo ak2_hi
  have hD2_pos : 0 < D2 := by dsimp only [D2]; nlinarith
  have hD2_3 : 0 < D2 ^ 3 := pow_pos hD2_pos 3
  suffices hpoly : 0 < D2 ^ 3 * (h2 * ak1_lo ^ 2 - h1 * ak2_hi ^ 2) by
    exact sub_pos.mp (pos_of_mul_pos_right hpoly hD2_3.le)
  let t : ℝ := kr - 9
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hkr_eq : kr = 9 + t := by dsimp only [t]; ring
  have hD2_ne : D2 ≠ 0 := hD2_pos.ne'
  have hu2_mul : D2 * u2 = -(1 + D1 * u_lo) := by
    dsimp only [u2]; exact mul_div_cancel₀ _ hD2_ne
  have hprod : D2 ^ 3 * (h2 * ak1_lo ^ 2 - h1 * ak2_hi ^ 2) =
      (D2 * h2) * (D2 * ak1_lo) ^ 2 - (D2 * h1) * (D2 * ak2_hi) ^ 2 := by ring
  have hDh1 : D2 * h1 = D2 * (1 + (kr - 4) * u_lo) - (kr - 3) * (D2 * u2) := by
    dsimp only [h1]; ring
  have hDh2 : D2 * h2 = D2 * (1 - 2 * u_lo) + (D2 * u2) := by
    dsimp only [h2]; ring
  have hDy : D2 * y_lo = D2 * (1732 / 1000) - (D2 * u2) * (100 / 311) := by
    dsimp only [y_lo]; ring
  have hDak1 : D2 * ak1_lo = (kr - 3) * (D2 * y_lo) - D2 * (1 + (17 / 10) * (kr - 4)) := by
    dsimp only [ak1_lo]; ring
  have hDak2 : D2 * ak2_hi = D2 * (24 / 10) - D2 * y_lo := by
    dsimp only [ak2_hi]; ring
  have hid : D2 ^ 3 * (h2 * ak1_lo ^ 2 - h1 * ak2_hi ^ 2) =
      (15914544147999 : ℝ) / 302253125000 +
      ((2506317414248763 : ℝ) / 12090125000000) * t +
      ((1549279580287173 : ℝ) / 9672100000000) * t ^ 2 +
      ((5641864279288397 : ℝ) / 96721000000000) * t ^ 3 +
      ((147472251812611 : ℝ) / 12090125000000) * t ^ 4 +
      ((75490561285703 : ℝ) / 48360500000000) * t ^ 5 +
      ((5892991157647 : ℝ) / 48360500000000) * t ^ 6 +
      ((1672900739 : ℝ) / 311000000000) * t ^ 7 +
      ((813 : ℝ) / 7812500) * t ^ 8 := by
    rw [hprod, hDh1, hDh2, hDak1, hDak2, hDy, hu2_mul]
    dsimp only [D1, D2, u_lo]
    rw [hkr_eq]
    ring
  rw [hid]
  positivity

private noncomputable def johnsonU2 (kr u1 : ℝ) : ℝ :=
  -(1 + 2 * (kr - 2) * u1) / ((kr - 2) * (kr - 3) / 2)

private noncomputable def johnsonF (kr u1 : ℝ) : ℝ :=
  let u2 := johnsonU2 kr u1
  let x := gInv u1
  let y := gInv u2
  let k1 := (1 - y) + (kr - 4) * (x - y)
  let k2 := (1 - y) - 2 * (x - y)
  let h1 := (1 - u2) + (kr - 4) * (u1 - u2)
  let h2 := (1 - u2) - 2 * (u1 - u2)
  h1 * k2 ^ 2 - h2 * k1 ^ 2

private lemma johnson_u1_range {kr u1 : ℝ} (hk9 : (9 : ℝ) ≤ kr)
    (hu1 : u1 ∈ Icc ((187 : ℝ) / 2000) ((kr - 4) / (2 * (kr - 2)))) :
    u1 ∈ Ioo (-1 : ℝ) 1 := by
  have hhi_lt : (kr - 4) / (2 * (kr - 2)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨by linarith [hu1.1], by linarith [hu1.2]⟩

private lemma johnson_u2_range {kr u1 : ℝ} (hk9 : (9 : ℝ) ≤ kr)
    (hu1 : u1 ∈ Icc ((187 : ℝ) / 2000) ((kr - 4) / (2 * (kr - 2)))) :
    johnsonU2 kr u1 ∈ Ioo (-1 : ℝ) 0 := by
  have hD2_pos : 0 < (kr - 2) * (kr - 3) / 2 := by nlinarith
  have hu1_pos : 0 < u1 := by linarith [hu1.1]
  have hhi_lt : (kr - 4) / (2 * (kr - 2)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hu1_lt : u1 < 1 / 2 := lt_of_le_of_lt hu1.2 hhi_lt
  unfold johnsonU2
  constructor
  · rw [lt_div_iff₀ hD2_pos]
    nlinarith
  · exact div_neg_of_neg_of_pos (by nlinarith) hD2_pos

private lemma johnsonF_cont {kr : ℝ} (hk9 : (9 : ℝ) ≤ kr) :
    ContinuousOn (johnsonF kr) (Icc ((187 : ℝ) / 2000) ((kr - 4) / (2 * (kr - 2)))) := by
  let S := Icc ((187 : ℝ) / 2000) ((kr - 4) / (2 * (kr - 2)))
  have hu2_cont : ContinuousOn (johnsonU2 kr) S := by
    unfold johnsonU2; fun_prop
  have hx_cont : ContinuousOn gInv S :=
    continuousOn_gInv.mono fun u hu => by
      have h := johnson_u1_range hk9 hu; exact ⟨h.1.le, h.2.le⟩
  have hy_cont : ContinuousOn (fun u => gInv (johnsonU2 kr u)) S :=
    continuousOn_gInv.comp hu2_cont fun u hu => by
      have h := johnson_u2_range hk9 hu; exact ⟨h.1.le, h.2.le.trans zero_le_one⟩
  unfold johnsonF
  dsimp only
  fun_prop

private lemma johnsonF_hi_pos {kr : ℝ} (hk9 : (9 : ℝ) ≤ kr) :
    0 < johnsonF kr ((kr - 4) / (2 * (kr - 2))) := by
  let u_hi : ℝ := (kr - 4) / (2 * (kr - 2))
  have hu_lo_lt_hi : (187 : ℝ) / 2000 < u_hi := by
    dsimp only [u_hi]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000) (by linarith : (0 : ℝ) < 2 * (kr - 2))]
    linarith
  have hu_hi_mem : u_hi ∈ Icc ((187 : ℝ) / 2000) u_hi := ⟨hu_lo_lt_hi.le, le_refl _⟩
  have hh2_zero : (1 - johnsonU2 kr u_hi) - 2 * (u_hi - johnsonU2 kr u_hi) = 0 := by
    dsimp only [johnsonU2, u_hi]
    have h1 : kr - 2 ≠ 0 := by linarith
    have h2 : kr - 3 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  have hh1_pos : 0 < (1 - johnsonU2 kr u_hi) + (kr - 4) * (u_hi - johnsonU2 kr u_hi) := by
    have hu2_neg : johnsonU2 kr u_hi < 0 := (johnson_u2_range hk9 hu_hi_mem).2
    have hu1_pos : 0 < u_hi := by linarith
    nlinarith
  have hx_gt : (3 : ℝ) / 2 < gInv u_hi := by
    have hg32 : gCubic (3 / 2) = 9 / 16 := by unfold gCubic; norm_num
    have hhi_lt : u_hi < 9 / 16 := by
      dsimp only [u_hi]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hu1m := johnson_u1_range hk9 hu_hi_mem
    have hlt := (gInv_lt_iff (by norm_num : (9 : ℝ) / 16 ∈ Set.Icc (-1) 1)
      ⟨hu1m.1.le, hu1m.2.le⟩).mpr hhi_lt
    rwa [← hg32, gInv_gCubic (by norm_num)] at hlt
  have hy_lt : gInv (johnsonU2 kr u_hi) < 2 := by
    have hu2m := johnson_u2_range hk9 hu_hi_mem
    exact (gInv_mem_Ioo hu2m.1 (hu2m.2.trans zero_lt_one)).2
  have hk2_neg : (1 - gInv (johnsonU2 kr u_hi)) - 2 * (gInv u_hi - gInv (johnsonU2 kr u_hi)) < 0 := by
    linarith
  have hk2_sq_pos : 0 < ((1 - gInv (johnsonU2 kr u_hi)) - 2 * (gInv u_hi - gInv (johnsonU2 kr u_hi))) ^ 2 :=
    sq_pos_of_neg hk2_neg
  unfold johnsonF
  dsimp only
  rw [hh2_zero, zero_mul, sub_zero]
  exact mul_pos hh1_pos hk2_sq_pos

private lemma johnsonF_lo_neg {kr : ℝ} (hk9 : (9 : ℝ) ≤ kr) :
    johnsonF kr ((187 : ℝ) / 2000) < 0 := by
  let u_lo : ℝ := 187 / 2000
  have hu_lo_lt_hi : u_lo < (kr - 4) / (2 * (kr - 2)) := by
    dsimp only [u_lo]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000) (by linarith : (0 : ℝ) < 2 * (kr - 2))]
    linarith
  have hu_lo_mem : u_lo ∈ Icc u_lo ((kr - 4) / (2 * (kr - 2))) := ⟨le_refl _, hu_lo_lt_hi.le⟩
  have hx_lo : gInv u_lo = 17 / 10 := by
    have hg : gCubic (17 / 10) = u_lo := by unfold gCubic; dsimp only [u_lo]; norm_num
    rw [← hg, gInv_gCubic (by norm_num)]
  set u2 := johnsonU2 kr u_lo
  set y := gInv u2
  have hu2_mem : u2 ∈ Ioo (-1 : ℝ) 0 := johnson_u2_range hk9 hu_lo_mem
  have hu2_cc : u2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu2_mem.1.le, hu2_mem.2.le.trans zero_le_one⟩
  have hy_mem : y ∈ Ioo (1 : ℝ) 2 := gInv_mem_Ioo hu2_mem.1 (hu2_mem.2.trans zero_lt_one)
  have hgy : gCubic y = u2 := gCubic_gInv hu2_cc
  have hy_gt_1732 : (1732 : ℝ) / 1000 < y := by
    have hg : gCubic (1732 / 1000) > 0 := by unfold gCubic; norm_num
    have h1 : gCubic (1732 / 1000) ∈ Set.Icc (-1 : ℝ) 1 := by unfold gCubic; norm_num
    have hlt := (gInv_lt_iff h1 hu2_cc).mpr (hu2_mem.2.trans hg)
    rwa [gInv_gCubic (by norm_num)] at hlt
  have hD2_pos : 0 < (kr - 2) * (kr - 3) / 2 := by nlinarith
  have hu2_gt_115 : -(115 : ℝ) / 1000 < u2 := by
    dsimp only [u2, johnsonU2, u_lo]
    rw [lt_div_iff₀ hD2_pos]
    nlinarith
  have hy_lt_177 : y < (177 : ℝ) / 100 := by
    have hg : gCubic (177 / 100) < -(115 : ℝ) / 1000 := by unfold gCubic; norm_num
    have h1 : gCubic (177 / 100) ∈ Set.Icc (-1 : ℝ) 1 := by unfold gCubic; norm_num
    have hlt := (gInv_lt_iff hu2_cc h1).mpr (hg.trans hu2_gt_115)
    rwa [gInv_gCubic (by norm_num)] at hlt
  let y_lo : ℝ := 1732 / 1000 + (-u2) * (100 / 311)
  have hy_ge_lo : y_lo ≤ y := by
    have hsec : gCubic (1732 / 1000) - gCubic y =
        (y - 1732 / 1000) * (y ^ 2 + (1732 / 1000) * y + (1732 / 1000) ^ 2 - 3) / 2 := by
      unfold gCubic; ring
    have hslope : (y ^ 2 + (1732 / 1000) * y + (1732 / 1000) ^ 2 - 3) / 2 ≤ 311 / 100 := by
      nlinarith
    have hg0 : (0 : ℝ) < gCubic (1732 / 1000) := by unfold gCubic; norm_num
    rw [hgy] at hsec
    have h1 : -u2 ≤ (y - 1732 / 1000) * (311 / 100) := by nlinarith
    dsimp only [y_lo]
    linarith
  let h1 := (1 - u2) + (kr - 4) * (u_lo - u2)
  let h2 := (1 - u2) - 2 * (u_lo - u2)
  let k1 := (1 - y) + (kr - 4) * (17 / 10 - y)
  let k2 := (1 - y) - 2 * (17 / 10 - y)
  let ak1_lo : ℝ := (kr - 3) * y_lo - (1 + (17 / 10) * (kr - 4))
  let ak2_hi : ℝ := (24 / 10) - y_lo
  have hh1_pos : 0 < h1 := by dsimp only [h1, u_lo]; nlinarith [hu2_mem.2]
  have hh2_pos : 0 < h2 := by dsimp only [h2, u_lo]; linarith [hu2_gt_115]
  have hak1_pos : 0 < ak1_lo := by dsimp only [ak1_lo, y_lo]; nlinarith [hu2_mem.2]
  have hk1_le : k1 ≤ -ak1_lo := by dsimp only [k1, ak1_lo]; nlinarith
  have hk1_sq : ak1_lo ^ 2 ≤ k1 ^ 2 := by nlinarith
  have hk2_neg : k2 < 0 := by dsimp only [k2]; linarith
  have hk2_ge : -ak2_hi ≤ k2 := by dsimp only [k2, ak2_hi]; linarith
  have hk2_sq : k2 ^ 2 ≤ ak2_hi ^ 2 := by nlinarith
  have hcomp : h1 * ak2_hi ^ 2 < h2 * ak1_lo ^ 2 := johnson_poly_bound kr hk9
  have hA : h1 * k2 ^ 2 ≤ h1 * ak2_hi ^ 2 := mul_le_mul_of_nonneg_left hk2_sq hh1_pos.le
  have hB : h2 * ak1_lo ^ 2 ≤ h2 * k1 ^ 2 := mul_le_mul_of_nonneg_left hk1_sq hh2_pos.le
  have hltF : h1 * k2 ^ 2 - h2 * k1 ^ 2 < 0 := by linarith only [hcomp, hA, hB]
  change ((1 - u2) + (kr - 4) * (u_lo - u2)) * ((1 - y) - 2 * (gInv u_lo - y)) ^ 2 -
    ((1 - u2) - 2 * (u_lo - u2)) * ((1 - y) + (kr - 4) * (gInv u_lo - y)) ^ 2 < 0
  rw [hx_lo]
  exact hltF

/-- Existence of the Johnson-family parameters `(x, y)` for all `k >= 9`. -/
private lemma exists_johnson_params (k : ℕ) (hk : 9 ≤ k) :
    let kr : ℝ := (k : ℝ)
    let D1 : ℝ := 2 * (kr - 2)
    let D2 : ℝ := (kr - 2) * (kr - 3) / 2
    ∃ x y scale : ℝ,
      1 < x ∧ x < y ∧ y < 2 ∧ 0 < scale ∧
      let u1 := gCubic x
      let u2 := gCubic y
      let k1 := (1 - y) + (kr - 4) * (x - y)
      let k2 := (1 - y) - 2 * (x - y)
      let h1 := (1 - u2) + (kr - 4) * (u1 - u2)
      let h2 := (1 - u2) - 2 * (u1 - u2)
      1 + D1 * u1 + D2 * u2 = 0 ∧
      0 < h1 ∧ 0 < h2 ∧
      h1 = scale * k1 ^ 2 ∧ h2 = scale * k2 ^ 2 := by
  intro kr D1 D2
  have hk9 : (9 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hk
  have hD2_pos : 0 < D2 := by dsimp only [D2]; nlinarith
  let u_lo : ℝ := 187 / 2000
  let u_hi : ℝ := (kr - 4) / (2 * (kr - 2))
  have hu_lo_lt_hi : u_lo < u_hi := by
    dsimp only [u_lo, u_hi]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000) (by linarith : (0 : ℝ) < 2 * (kr - 2))]
    linarith
  have hF_cont := johnsonF_cont hk9
  have hF_hi_pos := johnsonF_hi_pos hk9
  have hF_lo_neg := johnsonF_lo_neg hk9
  have h0_mem : (0 : ℝ) ∈ Icc (johnsonF kr u_lo) (johnsonF kr u_hi) := ⟨hF_lo_neg.le, hF_hi_pos.le⟩
  obtain ⟨u1, hu1_mem, hFu1⟩ := intermediate_value_Icc hu_lo_lt_hi.le hF_cont h0_mem
  have hu1_lt_hi : u1 < u_hi := by
    by_contra hge
    have heq : u1 = u_hi := le_antisymm hu1_mem.2 (not_lt.mp hge)
    rw [heq] at hFu1
    exact hF_hi_pos.ne' hFu1
  let u2 := johnsonU2 kr u1
  let x := gInv u1
  let y := gInv u2
  have hu1_ioo : u1 ∈ Ioo (-1 : ℝ) 1 := johnson_u1_range hk9 hu1_mem
  have hu2_ioo : u2 ∈ Ioo (-1 : ℝ) 0 := johnson_u2_range hk9 hu1_mem
  have hu1_cc : u1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu1_ioo.1.le, hu1_ioo.2.le⟩
  have hu2_cc : u2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu2_ioo.1.le, hu2_ioo.2.le.trans zero_le_one⟩
  have hx_ioo : x ∈ Ioo (1 : ℝ) 2 := gInv_mem_Ioo hu1_ioo.1 hu1_ioo.2
  have hy_ioo : y ∈ Ioo (1 : ℝ) 2 := gInv_mem_Ioo hu2_ioo.1 (hu2_ioo.2.trans zero_lt_one)
  have hu1_pos : 0 < u1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 187 / 2000) hu1_mem.1
  have hxy : x < y := (gInv_lt_iff hu1_cc hu2_cc).mpr (hu2_ioo.2.trans hu1_pos)
  have hgx : gCubic x = u1 := gCubic_gInv hu1_cc
  have hgy : gCubic y = u2 := gCubic_gInv hu2_cc
  have hsum0 : 1 + D1 * u1 + D2 * u2 = 0 := by
    have hmul : D2 * u2 = -(1 + D1 * u1) := by
      dsimp only [u2, johnsonU2, D1, D2]
      exact mul_div_cancel₀ _ hD2_pos.ne'
    linarith only [hmul]
  let k1 := (1 - y) + (kr - 4) * (x - y)
  let k2 := (1 - y) - 2 * (x - y)
  let h1 := (1 - u2) + (kr - 4) * (u1 - u2)
  let h2 := (1 - u2) - 2 * (u1 - u2)
  have hh1_pos : 0 < h1 := by
    dsimp only [h1]
    have h1a : 0 < 1 - u2 := by linarith only [hu2_ioo.2]
    have h1b : 0 < (kr - 4) * (u1 - u2) := mul_pos (by linarith only [hk9]) (by linarith only [hu1_pos, hu2_ioo.2])
    linarith only [h1a, h1b]
  have hh2_pos : 0 < h2 := by
    dsimp only [u_hi] at hu1_lt_hi
    have hlin : u1 * (2 * (kr - 2)) < kr - 4 :=
      (lt_div_iff₀ (by linarith only [hk9] : (0 : ℝ) < 2 * (kr - 2))).mp hu1_lt_hi
    have hmul : D2 * u2 = -(1 + D1 * u1) := by
      dsimp only [u2, johnsonU2, D1, D2]
      exact mul_div_cancel₀ _ hD2_pos.ne'
    have hDh2 : D2 * h2 = (kr - 1) * (kr - 4 - u1 * (2 * (kr - 2))) / 2 := by
      have h1' : D2 * h2 = D2 * (1 - 2 * u1) + D2 * u2 := by dsimp only [h2]; ring
      rw [h1', hmul]
      dsimp only [D1, D2]
      ring
    have hpos_num : 0 < D2 * h2 := by
      rw [hDh2]
      have h1a : 0 < kr - 1 := by linarith only [hk9]
      have h1b : 0 < kr - 4 - u1 * (2 * (kr - 2)) := by linarith only [hlin]
      positivity
    exact pos_of_mul_pos_right hpos_num hD2_pos.le
  have hk1_neg : k1 < 0 := by
    dsimp only [k1]
    have h1a : 1 - y < 0 := by linarith only [hy_ioo.1]
    have h1b : (kr - 4) * (x - y) < 0 :=
      mul_neg_of_pos_of_neg (by linarith only [hk9]) (sub_neg.mpr hxy)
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

end JohnsonRoot

section JohnsonGraph

private lemma card_pairs (k : ℕ) :
    Fintype.card {S : Finset (Fin k) // S.card = 2} = k.choose 2 := by
  have h1 : Fintype.card {S : Finset (Fin k) // S.card = 2} =
      ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma choose_two_pos {k : ℕ} (hk : 9 ≤ k) : 1 ≤ k.choose 2 := by
  have h := Nat.choose_two_right k
  have hk1 : 8 ≤ k - 1 := by omega
  have : 2 * 36 ≤ k * (k - 1) := by nlinarith
  omega

private theorem johnson_H1 : OMA.R_arxiv_2610_01216_R1_H2_R1.H1 := by
  classical
  intro k hk
  let n : ℕ := k.choose 2 - 1
  have hcpos : 1 ≤ k.choose 2 := choose_two_pos hk
  have hn1 : n + 1 = k.choose 2 := by omega
  let Pair := {S : Finset (Fin k) // S.card = 2}
  have hcard : Fintype.card (Fin (n + 1)) = Fintype.card Pair := by
    rw [Fintype.card_fin, card_pairs, hn1]
  let e : Fin (n + 1) ≃ Pair := Fintype.equivOfCardEq hcard
  -- Incidence matrix N : (Fin (n + 1)) × (Fin k) → ℝ
  let N : Matrix (Fin (n + 1)) (Fin k) ℝ := Matrix.of fun i p => if p ∈ (e i).1 then 1 else 0
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := N * Nᵀ
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun _ _ => (Fintype.card (Fin (n + 1)) : ℝ)⁻¹
  let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun _ _ => 1
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if i ≠ j ∧ ((e i).1 ∩ (e j).1).Nonempty then 1 else 0
  have hN_rowsum : ∀ i : Fin (n + 1), ∑ p : Fin k, N i p = 2 := fun i => by
    simp only [N, Matrix.of_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast (e i).2
  have hN_colsum : ∀ p : Fin k, ∑ i : Fin (n + 1), N i p = (k : ℝ) - 1 := fun p => by
    simp only [N, Matrix.of_apply, Finset.sum_boole]
    have hcnt : (Finset.univ.filter fun i : Fin (n + 1) => p ∈ (e i).1).card = k - 1 := by
      have hbij : (Finset.univ.filter fun i : Fin (n + 1) => p ∈ (e i).1).card =
          ((Finset.univ : Finset (Fin k)).erase p).card := by
        have hne_er : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => p ∈ (e i).1),
            ((e i).1.erase p).Nonempty := fun i hi => by
          have hmem : p ∈ (e i).1 := (Finset.mem_filter.mp hi).2
          rw [← Finset.card_pos, Finset.card_erase_of_mem hmem, (e i).2]
          omega
        refine Finset.card_bij (fun i hi => ((e i).1.erase p).min' (hne_er i hi)) ?_ ?_ ?_
        · intro i hi
          have hmem := Finset.min'_mem ((e i).1.erase p) (hne_er i hi)
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmem).1, Finset.mem_univ _⟩
        · intro i1 hi1 i2 hi2 heq
          have hp1 : p ∈ (e i1).1 := (Finset.mem_filter.mp hi1).2
          have hp2 : p ∈ (e i2).1 := (Finset.mem_filter.mp hi2).2
          have hc1 : ((e i1).1.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp1, (e i1).2]
          have hc2 : ((e i2).1.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp2, (e i2).2]
          obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp hc1
          obtain ⟨q2, hq2⟩ := Finset.card_eq_one.mp hc2
          have hmin1 : ((e i1).1.erase p).min' (hne_er i1 hi1) = q1 := by simp [hq1]
          have hmin2 : ((e i2).1.erase p).min' (hne_er i2 hi2) = q2 := by simp [hq2]
          have hqeq : q1 = q2 := by rw [← hmin1, ← hmin2]; exact heq
          have hset : (e i1).1 = (e i2).1 := by
            rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, hq1, hq2, hqeq]
          exact e.injective (Subtype.ext hset)
        · intro q hq
          have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
          let S : Pair := ⟨{p, q}, Finset.card_pair hqp.symm⟩
          refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [S]
          · have her : (e (e.symm S)).1.erase p = {q} := by
              rw [e.apply_symm_apply]
              ext x
              simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hxp, rfl | rfl⟩
                · exact absurd rfl hxp
                · rfl
              · rintro rfl
                exact ⟨hqp, Or.inr rfl⟩
            simp only [her, Finset.min'_singleton]
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    rw [hcnt, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  -- Check B = 2 • 1 + A
  have hB_eq : B = (2 : ℝ) • 1 + A := by
    ext i j
    simp only [B, N, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hsum_inter : ∑ p : Fin k, (if p ∈ (e i).1 then (1 : ℝ) else 0) *
        (if p ∈ (e j).1 then (1 : ℝ) else 0) = (((e i).1 ∩ (e j).1).card : ℝ) := by
      have hterm : ∀ p : Fin k, (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if p ∈ (e j).1 then (1 : ℝ) else 0) = if p ∈ (e i).1 ∩ (e j).1 then 1 else 0 := fun p => by
        by_cases h1 : p ∈ (e i).1 <;> by_cases h2 : p ∈ (e j).1 <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_inter]
    by_cases hij : i = j
    · subst hij
      simp [(e i).2]
    · simp only [hij, ite_false, mul_zero, zero_add, ne_eq, not_false_eq_true, true_and]
      by_cases hne : ((e i).1 ∩ (e j).1).Nonempty
      · rw [if_pos hne]
        have hlt : ((e i).1 ∩ (e j).1).card < 2 := by
          by_contra hge
          have hle : ((e i).1 ∩ (e j).1).card ≤ (e i).1.card := Finset.card_le_card Finset.inter_subset_left
          have heq_card : ((e i).1 ∩ (e j).1).card = (e i).1.card := by have := (e i).2; omega
          have hsub : (e i).1 ⊆ (e j).1 := by
            have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq heq_card.symm)
            rw [← this]; exact Finset.inter_subset_right
          have hset := Finset.eq_of_subset_of_card_le hsub (by rw [(e i).2, (e j).2])
          exact hij (e.injective (Subtype.ext hset))
        have hpos : 0 < ((e i).1 ∩ (e j).1).card := Finset.card_pos.mpr hne
        have : ((e i).1 ∩ (e j).1).card = 1 := by omega
        rw [this, Nat.cast_one]
      · rw [if_neg hne]
        have : ((e i).1 ∩ (e j).1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        rw [this, Nat.cast_zero]
  -- Check Nᵀ * N = (k - 2) • 1 + J_k
  have hNTN : Nᵀ * N = ((k : ℝ) - 2) • 1 + Matrix.of (fun _ _ : Fin k => (1 : ℝ)) := by
    ext p q
    simp only [N, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, mul_one]
      have hsq : ∑ i : Fin (n + 1), (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if p ∈ (e i).1 then (1 : ℝ) else 0) = ∑ i : Fin (n + 1), N i p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : p ∈ (e i).1 <;> simp [N, h]
      rw [hsq, hN_colsum p]
      ring
    · simp only [hpq, ite_false, mul_zero, zero_add]
      let S0 : Pair := ⟨{p, q}, Finset.card_pair hpq⟩
      let i0 : Fin (n + 1) := e.symm S0
      have hterm : ∀ i : Fin (n + 1), (if p ∈ (e i).1 then (1 : ℝ) else 0) *
          (if q ∈ (e i).1 then (1 : ℝ) else 0) = if i = i0 then 1 else 0 := fun i => by
        by_cases hi : i = i0
        · subst hi
          have h1 : p ∈ (e i0).1 := by simp [i0, S0]
          have h2 : q ∈ (e i0).1 := by simp [i0, S0]
          simp [h1, h2]
        · rw [if_neg hi]
          by_cases h1 : p ∈ (e i).1
          · by_cases h2 : q ∈ (e i).1
            · exfalso
              have hsub : {p, q} ⊆ (e i).1 := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
                · exact h1
                · rw [Finset.mem_singleton.mp hz2]; exact h2
              have hset := Finset.eq_of_subset_of_card_le hsub (by rw [(e i).2, Finset.card_pair hpq])
              have hei : e i = S0 := Subtype.ext hset.symm
              exact hi (e.injective (by rw [hei, e.apply_symm_apply]))
            · simp [h1, h2]
          · simp [h1]
      simp_rw [hterm]
      simp
  -- Verify MorleyProjectors.exists_projectors hypotheses for B, C with b = k - 2, c = 2 * (k - 1)
  let kr : ℝ := (k : ℝ)
  let b : ℝ := kr - 2
  let c : ℝ := 2 * (kr - 1)
  have hcard_real : (Fintype.card (Fin (n + 1)) : ℝ) = kr * (kr - 1) / 2 := by
    rw [Fintype.card_fin, hn1, Nat.choose_two_right]
    have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
    have hm_r : (k : ℝ) * ((k : ℝ) - 1) = 2 * (m : ℝ) := by
      have : (k * (k - 1) : ℕ) = 2 * m := hm
      have hcast := congrArg (fun x : ℕ => (x : ℝ)) this
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
      exact hcast
    dsimp only [kr]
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
        = ∑ j : Fin (n + 1), ∑ p : Fin k, N i p * N j p := by
            refine Finset.sum_congr rfl fun j _ => ?_; simp [B, Matrix.mul_apply]
      _ = ∑ p : Fin k, N i p * ∑ j : Fin (n + 1), N j p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ = ∑ p : Fin k, N i p * (kr - 1) := by
            refine Finset.sum_congr rfl fun p _ => by rw [hN_colsum p]
      _ = (∑ p : Fin k, N i p) * (kr - 1) := by rw [← Finset.sum_mul]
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
    have hNJN : N * Matrix.of (fun _ _ : Fin k => (1 : ℝ)) * Nᵀ = (c * (c - b)) • C := by
      ext i j
      simp only [C, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hlhs : ∑ p : Fin k, (∑ q : Fin k, N i q * 1) * N j p = 4 := by
        simp only [mul_one, hN_rowsum i, ← Finset.mul_sum, hN_rowsum j]
        norm_num
      rw [hlhs, hcard_real]
      have hk9 : (9 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hk
      have hne1 : kr ≠ 0 := by linarith
      have hne2 : kr - 1 ≠ 0 := by linarith
      dsimp only [b, c]
      field_simp [hne1, hne2]
      ring
    rw [hNJN]
  have hb_ne : b ≠ 0 := by
    have hk9 : (9 : ℝ) ≤ kr := by dsimp only [kr]; exact_mod_cast hk
    dsimp only [b]; linarith
  obtain ⟨E1, E2, hE1t, hE2t, hE11, hE22, hE12, hEsum, hB_spec⟩ :=
    MorleyProjectors.exists_projectors B C b c hb_ne hBt hCt hCC hBC hCB hBB
  -- Get Johnson parameters (x, y, scale)
  obtain ⟨x, y, scale, hx1, hxy, hy2, hscale, hsum0, hh1_pos, hh2_pos, hcoef1, hcoef2⟩ :=
    exists_johnson_params k hk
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
  have hA_spec : A = (c - 2) • C + (b - 2) • E1 + (-2 : ℝ) • E2 := by
    have hA_eq : A = B - (2 : ℝ) • 1 := by rw [hB_eq]; abel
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
  let k0 : ℝ := (1 - y) + (x - y) * (c - 2) + y * (Fintype.card (Fin (n + 1)) : ℝ)
  let k1 : ℝ := (1 - y) + (kr - 4) * (x - y)
  let k2 : ℝ := (1 - y) - 2 * (x - y)
  let h1 : ℝ := (1 - u2) + (kr - 4) * (u1 - u2)
  let h2 : ℝ := (1 - u2) - 2 * (u1 - u2)
  have hK_spec : K = k0 • C + k1 • E1 + k2 • E2 := by
    rw [show K = (1 - y) • 1 + (x - y) • A + y • J from rfl, hone_eq, hA_spec, hJ_eq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [k0, k1, k2, b]
    ring
  have hH_spec : normalGram K = h1 • E1 + h2 • E2 := by
    rw [hH_eq, hone_eq, hA_spec, hJ_eq]
    have hh0 : (1 - u2) + (u1 - u2) * (c - 2) + u2 * (Fintype.card (Fin (n + 1)) : ℝ) = 0 := by
      rw [hcard_real]
      dsimp only [c]
      have : (1 - u2) + (u1 - u2) * (2 * (kr - 1) - 2) + u2 * (kr * (kr - 1) / 2) =
          1 + 2 * (kr - 2) * u1 + (kr - 2) * (kr - 3) / 2 * u2 := by ring
      rw [this]
      exact hsum0
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : (1 - u2) * C i j + (u1 - u2) * ((c - 2) * C i j) +
        u2 * ((Fintype.card (Fin (n + 1)) : ℝ) * C i j) = 0 := by
      calc (1 - u2) * C i j + (u1 - u2) * ((c - 2) * C i j) +
            u2 * ((Fintype.card (Fin (n + 1)) : ℝ) * C i j)
          = ((1 - u2) + (u1 - u2) * (c - 2) + u2 * (Fintype.card (Fin (n + 1)) : ℝ)) * C i j := by ring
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
      hne_set (Finset.eq_of_subset_of_card_le hsub (by rw [(e i).2, (e j).2]))
    obtain ⟨a, ha_i, ha_notj⟩ := Finset.not_subset.mp hnot_sub
    have hunion_lt : ((e i).1 ∪ (e j).1).card < (Finset.univ : Finset (Fin k)).card := by
      have h1 : ((e i).1 ∪ (e j).1).card ≤ (e i).1.card + (e j).1.card := Finset.card_union_le _ _
      rw [(e i).2, (e j).2] at h1
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hdiff_ne : (Finset.univ \ ((e i).1 ∪ (e j).1)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    obtain ⟨c0, hc0⟩ := hdiff_ne
    have hc0_not : c0 ∉ (e i).1 ∪ (e j).1 := (Finset.mem_sdiff.mp hc0).2
    have hc0_noti : c0 ∉ (e i).1 := fun h => hc0_not (Finset.mem_union_left _ h)
    have hc0_notj : c0 ∉ (e j).1 := fun h => hc0_not (Finset.mem_union_right _ h)
    have hac : a ≠ c0 := fun h => hc0_noti (h ▸ ha_i)
    let W : Pair := ⟨{a, c0}, Finset.card_pair hac⟩
    let w : Fin (n + 1) := e.symm W
    have hwi : w ≠ i := fun h => hc0_noti (by
      have : (e w).1 = (e i).1 := congrArg (fun z => (e z).1) h
      rw [← this]; simp [w, W])
    have hwj : w ≠ j := fun h => hc0_notj (by
      have : (e w).1 = (e j).1 := congrArg (fun z => (e z).1) h
      rw [← this]; simp [w, W])
    have hmeet_i : ((e i).1 ∩ (e w).1).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha_i, by simp [w, W]⟩⟩
    have hdisj_j : ¬ ((e j).1 ∩ (e w).1).Nonempty := by
      rintro ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzj, hzw⟩
      simp only [w, W, e.apply_symm_apply, Finset.mem_insert, Finset.mem_singleton] at hzw
      rcases hzw with rfl | rfl
      · exact ha_notj hzj
      · exact hc0_notj hzj
    refine ⟨w, hwi, hwj, ?_⟩
    rw [hK_entry i w, if_neg hwi.symm, if_pos hmeet_i,
      hK_entry j w, if_neg hwj.symm, if_neg hdisj_j]
    exact hxy.ne

end JohnsonGraph

end MorleyJohnsonH1

theorem OMA.solution : OMA.R_arxiv_2610_01216_R1_H2_R1.H1 :=
  MorleyJohnsonH1.johnson_H1
