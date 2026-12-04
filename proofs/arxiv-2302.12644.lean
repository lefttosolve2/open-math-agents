import OMAStatements.S_arxiv_2302_12644

open Set
open scoped BigOperators

namespace OMA.S_arxiv_2302_12644

private abbrev Signal := Fin 4 → ℝ

private lemma conv_zero (x : Signal) : autoconvolution x 0 = x 0 ^ 2 := by
  simp [autoconvolution, pow_two]

private lemma conv_one (x : Signal) : autoconvolution x 1 = 2 * x 0 * x 1 := by
  simp [autoconvolution, Fin.sum_univ_four]
  ring

private lemma conv_two (x : Signal) :
    autoconvolution x 2 = x 1 ^ 2 + 2 * x 0 * x 2 := by
  simp [autoconvolution, Fin.sum_univ_four]
  ring

private lemma conv_three (x : Signal) :
    autoconvolution x 3 = 2 * x 0 * x 3 + 2 * x 1 * x 2 := by
  simp [autoconvolution, Fin.sum_univ_four]
  ring

/-- The normalized output region, including its boundary at zero initial output.
For positive initial output the two polynomial inequalities are exactly the
nonnegativity requirements on the last two coefficients of the square root. -/
private def outputs : Set Signal :=
  Icc 0 1 ∩ {q | (∑ i, q i) = 1} ∩
    {q | q 1 ^ 2 ≤ 4 * q 0 * q 2} ∩
    {q | q 1 * (4 * q 0 * q 2 - q 1 ^ 2) ≤ 8 * q 0 ^ 2 * q 3}

private lemma compact_outputs : IsCompact outputs := by
  apply isCompact_Icc.of_isClosed_subset
  · apply IsClosed.inter (IsClosed.inter (IsClosed.inter isClosed_Icc ?_) ?_) ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact fun _ h => h.1.1.1

private lemma out_nonneg {q : Signal} (h : q ∈ outputs) (i : Fin 4) : 0 ≤ q i :=
  h.1.1.1.1 i

private lemma out_le_one {q : Signal} (h : q ∈ outputs) (i : Fin 4) : q i ≤ 1 :=
  h.1.1.1.2 i

private lemma out_sum {q : Signal} (h : q ∈ outputs) : (∑ i, q i) = 1 :=
  h.1.1.2

private lemma out_middle {q : Signal} (hq : q ∈ outputs) (h0 : 0 < q 0)
    (heq : q 1 = 2 * q 0) : q 2 ≤ 1 / 2 := by
  have h := hq.2
  change q 1 * (4 * q 0 * q 2 - q 1 ^ 2) ≤ 8 * q 0 ^ 2 * q 3 at h
  rw [heq] at h
  have hh : (8 * q 0 ^ 2) * (q 2 - q 0) ≤ (8 * q 0 ^ 2) * q 3 := by
    convert h using 1
    ring
  have h3 := le_of_mul_le_mul_left hh (by positivity : 0 < 8 * q 0 ^ 2)
  have hs := out_sum hq
  rw [Fin.sum_univ_four, heq] at hs
  linarith

private lemma realize {q : Signal} (hq : q ∈ outputs) (h0 : 0 < q 0) :
    ∃ x : Signal, (∀ i, 0 ≤ x i) ∧ autoconvolution x = q := by
  let a := Real.sqrt (q 0)
  have ha : 0 < a := Real.sqrt_pos.2 h0
  have ha2 : a ^ 2 = q 0 := Real.sq_sqrt h0.le
  let b := q 1 / (2 * a)
  let c := (q 2 - b ^ 2) / (2 * a)
  let d := (q 3 - 2 * b * c) / (2 * a)
  have hb' : 2 * a * b = q 1 := by
    dsimp [b]
    field_simp
  have hc' : b ^ 2 + 2 * a * c = q 2 := by
    dsimp [c]
    field_simp
    ring
  have hd' : 2 * a * d + 2 * b * c = q 3 := by
    dsimp [d]
    field_simp
    ring
  have hb : 0 ≤ b := div_nonneg (out_nonneg hq 1) (by positivity)
  have hc : 0 ≤ c := by
    have h := hq.1.2
    change q 1 ^ 2 ≤ 4 * q 0 * q 2 at h
    rw [← ha2, ← hb', ← hc'] at h
    have hh : (8 * a ^ 3) * 0 ≤ (8 * a ^ 3) * c := by nlinarith
    exact le_of_mul_le_mul_left hh (by positivity)
  have hd : 0 ≤ d := by
    have h := hq.2
    change q 1 * (4 * q 0 * q 2 - q 1 ^ 2) ≤ 8 * q 0 ^ 2 * q 3 at h
    rw [← ha2, ← hb', ← hc', ← hd'] at h
    have hh : (16 * a ^ 5) * 0 ≤ (16 * a ^ 5) * d := by nlinarith
    exact le_of_mul_le_mul_left hh (by positivity)
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha.le
    · exact hb
    · exact hc
    · exact hd
  · ext i
    fin_cases i
    · exact (conv_zero _).trans ha2
    · exact (conv_one _).trans hb'
    · exact (conv_two _).trans hc'
    · exact (conv_three _).trans hd'

private noncomputable def leftDatum (i : Fin 4) : ℝ :=
  if i.val = 0 then 1/2000 else if i.val = 1 then 1/1000000 else
    if i.val = 2 then 997499/1000000 else 1/500

private noncomputable def rightDatum (i : Fin 4) : ℝ :=
  if i.val = 0 then 1/1001000 else if i.val = 1 then 1998/1001000 else
    if i.val = 2 then 998001/1001000 else 1000/1001000

private lemma left_mem : leftDatum ∈ outputs := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change ∀ i, 0 ≤ leftDatum i
    intro i
    fin_cases i <;> norm_num [leftDatum]
  · change ∀ i, leftDatum i ≤ 1
    intro i
    fin_cases i <;> norm_num [leftDatum]
  all_goals norm_num [leftDatum, Fin.sum_univ_four, Fin.val_ofNat]

private lemma right_mem : rightDatum ∈ outputs := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · change ∀ i, 0 ≤ rightDatum i
    intro i
    fin_cases i <;> norm_num [rightDatum]
  · change ∀ i, rightDatum i ≤ 1
    intro i
    fin_cases i <;> norm_num [rightDatum]
  all_goals norm_num [rightDatum, Fin.sum_univ_four, Fin.val_ofNat]

private noncomputable def datum (t : ℝ) : Signal :=
  fun i => (1 - t) * leftDatum i + t * rightDatum i

private lemma datum_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 4) :
    0 < datum t i := by
  have hl : 0 < leftDatum i := by fin_cases i <;> norm_num [leftDatum, Fin.val_ofNat]
  have hr : 0 < rightDatum i := by fin_cases i <;> norm_num [rightDatum, Fin.val_ofNat]
  rcases ht.1.eq_or_lt with rfl | hp
  · simpa [datum] using hl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hl.le) (mul_pos hp hr)

private lemma datum_sum (t : ℝ) : (∑ i, datum t i) = 1 := by
  simp only [datum, Finset.sum_add_distrib, ← Finset.mul_sum, out_sum left_mem,
    out_sum right_mem]
  ring

private lemma datum_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 99/100 ≤ datum t 2 := by
  have hl : 99/100 ≤ leftDatum 2 := by norm_num [leftDatum, Fin.val_ofNat]
  have hr : 99/100 ≤ rightDatum 2 := by norm_num [rightDatum, Fin.val_ofNat]
  unfold datum
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hl),
    mul_nonneg ht.1 (sub_nonneg.mpr hr)]

private noncomputable def likelihood (t : ℝ) (q : Signal) : ℝ :=
  ∏ i, q i ^ datum t i

private noncomputable def logScore (t : ℝ) (q : Signal) : ℝ :=
  ∑ i, datum t i * Real.log (q i)

private lemma likelihood_eq {q : Signal} (hq : ∀ i, 0 < q i) (t : ℝ) :
    likelihood t q = Real.exp (logScore t q) := by
  simp only [likelihood, logScore, Real.exp_sum, Real.rpow_def_of_pos (hq _), mul_comm]

private lemma cont_likelihood :
    ContinuousOn (fun p : ℝ × Signal => likelihood p.1 p.2) (Icc 0 1 ×ˢ outputs) := by
  apply continuousOn_finsetProd
  intro i _
  exact (by fun_prop : ContinuousOn (fun p : ℝ × Signal => p.2 i) _).rpow
    (by unfold datum; fun_prop) (fun p hp => Or.inr (datum_pos hp.1 i))

private lemma likelihood_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {q : Signal} (i : Fin 4) (hi : q i = 0) : likelihood t q = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, Real.zero_rpow (datum_pos ht i).ne']

private lemma positive_max {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : Signal}
    (hq : q ∈ outputs) (hm : IsMaxOn (likelihood t) outputs q) : ∀ i, 0 < q i := by
  intro i
  by_contra! hi
  have z := le_antisymm hi (out_nonneg hq i)
  have hz := likelihood_zero ht i z
  have hp : 0 < likelihood t leftDatum := by
    rw [likelihood_eq (fun j => by fin_cases j <;> norm_num [leftDatum, Fin.val_ofNat])]
    positivity
  have hb : likelihood t leftDatum ≤ likelihood t q := hm left_mem
  linarith

private lemma middle_not_max {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : Signal}
    (hq : q ∈ outputs) (hm : IsMaxOn (likelihood t) outputs q) :
    q 1 ≠ 2 * q 0 := by
  intro he
  have hp := positive_max ht hq hm
  have h2 := out_middle hq (hp 0) he
  let L := Real.log (1/2 : ℝ)
  have hL : L < 0 := Real.log_neg (by norm_num) (by norm_num)
  have tmp (i : Fin 4) : Real.log (q i) ≤ 0 :=
    Real.log_nonpos (hp i).le (out_le_one hq i)
  have bad2 : Real.log (q 2) ≤ L := Real.log_le_log (hp 2) h2
  have hb : logScore t q ≤ datum t 2 * L := by
    rw [logScore, Fin.sum_univ_four]
    linarith [mul_nonpos_of_nonneg_of_nonpos (datum_pos ht 0).le (tmp 0),
      mul_nonpos_of_nonneg_of_nonpos (datum_pos ht 1).le (tmp 1),
      mul_nonpos_of_nonneg_of_nonpos (datum_pos ht 3).le (tmp 3),
      mul_le_mul_of_nonneg_left bad2 (datum_pos ht 2).le]
  have hbp : logScore t q ≤ (99 / 100) * L :=
    hb.trans (mul_le_mul_of_nonpos_right (datum_two ht) hL.le)
  have hl (i : Fin 4) : 0 < leftDatum i := by
    fin_cases i <;> norm_num [leftDatum, Fin.val_ofNat]
  have ha (i : Fin 4) : 24 * L ≤ Real.log (leftDatum i) := by
    have hpow : (1/2 : ℝ)^24 ≤ leftDatum i := by
      fin_cases i <;> norm_num [leftDatum, Fin.val_ofNat]
    have h := Real.log_le_log (by positivity : 0 < (1/2 : ℝ)^24) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have ha2 : L / 10 ≤ Real.log (leftDatum 2) := by
    have hpow : (1/2 : ℝ) ≤ leftDatum 2 ^ 10 := by
      norm_num [leftDatum, Fin.val_ofNat]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) hpow
    rw [Real.log_pow, Nat.cast_ofNat] at h
    dsimp [L]
    linarith
  have hs := datum_sum t
  rw [Fin.sum_univ_four] at hs
  have hgood : (24 * (1 - datum t 2) + datum t 2 / 10) * L ≤ logScore t leftDatum := by
    rw [logScore, Fin.sum_univ_four]
    nlinarith [mul_le_mul_of_nonneg_left (ha 0) (datum_pos ht 0).le,
      mul_le_mul_of_nonneg_left (ha 1) (datum_pos ht 1).le,
      mul_le_mul_of_nonneg_left ha2 (datum_pos ht 2).le,
      mul_le_mul_of_nonneg_left (ha 3) (datum_pos ht 3).le,
      congrArg (fun x : ℝ => x * L) hs]
  have hgp : (1/2 : ℝ) * L ≤ logScore t leftDatum :=
    (mul_le_mul_of_nonpos_right (by linarith [datum_two ht]) hL.le).trans hgood
  have hle : likelihood t leftDatum ≤ likelihood t q := hm left_mem
  rw [likelihood_eq hl, likelihood_eq hp, Real.exp_le_exp] at hle
  linarith

private lemma datum_max {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : datum t ∈ outputs) :
    IsMaxOn (likelihood t) outputs (datum t) := by
  intro q hq
  change likelihood t q ≤ likelihood t (datum t)
  by_cases hp : ∀ i, 0 < q i
  · rw [likelihood_eq hp, likelihood_eq (datum_pos ht), Real.exp_le_exp]
    have hterm (i : Fin 4) :
        datum t i * Real.log (q i) - datum t i * Real.log (datum t i) ≤ q i - datum t i := by
      have hratio := Real.log_le_sub_one_of_pos (div_pos (hp i) (datum_pos ht i))
      rw [Real.log_div (hp i).ne' (datum_pos ht i).ne'] at hratio
      have h := mul_le_mul_of_nonneg_left hratio (datum_pos ht i).le
      rwa [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ (datum_pos ht i).ne'] at h
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    simpa only [Finset.sum_sub_distrib, out_sum hq, out_sum hd, sub_self, sub_nonpos,
      logScore] using h
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    rw [likelihood_zero ht i (le_antisymm hi (out_nonneg hq i)),
      likelihood_eq (datum_pos ht)]
    positivity

private noncomputable def total (x : Signal) : ℝ := ∑ i, autoconvolution x i

private noncomputable def normalize (x : Signal) : Signal :=
  fun i => autoconvolution x i / total x

private lemma total_pos {x : Signal} (h : ∀ i, 0 < autoconvolution x i) : 0 < total x :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

private lemma normalize_mem {x : Signal} (hx : ∀ i, 0 ≤ x i)
    (hp : ∀ i, 0 < autoconvolution x i) : normalize x ∈ outputs := by
  have hs := total_pos hp
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i
    exact (div_pos (hp i) hs).le
  · intro i
    exact (div_le_one hs).2 (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i))
  · change (∑ i, autoconvolution x i / total x) = 1
    rw [← Finset.sum_div]
    exact div_self hs.ne'
  · change (normalize x 1)^2 ≤ 4 * normalize x 0 * normalize x 2
    simp only [normalize, conv_zero, conv_one, conv_two]
    field_simp
    nlinarith [mul_nonneg (pow_nonneg (hx 0) 3) (hx 2)]
  · change normalize x 1 * (4 * normalize x 0 * normalize x 2 - normalize x 1 ^ 2) ≤
      8 * normalize x 0 ^ 2 * normalize x 3
    simp only [normalize, conv_zero, conv_one, conv_two, conv_three]
    field_simp
    nlinarith [mul_nonneg (pow_nonneg (hx 0) 5) (hx 3)]

private lemma divergence_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : Signal}
    (hp : ∀ i, 0 < autoconvolution x i) :
    divergence (datum t) x = logScore t (datum t) - logScore t (normalize x) +
      (total x - Real.log (total x) - 1) := by
  unfold divergence
  calc
    _ = ∑ i, (datum t i * Real.log (datum t i) - datum t i * Real.log (normalize x i) -
        datum t i - datum t i * Real.log (total x) + autoconvolution x i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [normalize, Real.log_div (hp i).ne' (total_pos hp).ne',
        Real.log_div (datum_pos ht i).ne' (hp i).ne']
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        datum_sum, one_mul, logScore, total]
      ring

private lemma realized_min {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : Signal}
    (hq : q ∈ outputs) (hm : IsMaxOn (likelihood t) outputs q) {x : Signal}
    (hx : ∀ i, 0 ≤ x i) (hconv : autoconvolution x = q) : x ∈ minimizers (datum t) := by
  have hp := positive_max ht hq hm
  have hc (i : Fin 4) : 0 < autoconvolution x i := by simpa only [hconv] using hp i
  have hs : total x = 1 := by simp [total, hconv, out_sum hq]
  have hn : normalize x = q := by ext i; simp [normalize, hconv, hs]
  refine ⟨⟨hx, fun i _ => hc i⟩, ?_⟩
  intro z hz
  have hzp (i : Fin 4) := hz.2 i (datum_pos ht i)
  have hnm := normalize_mem hz.1 hzp
  have hpos (i : Fin 4) : 0 < normalize z i := div_pos (hzp i) (total_pos hzp)
  have hle : likelihood t (normalize z) ≤ likelihood t q := hm hnm
  rw [likelihood_eq hpos, likelihood_eq hp, Real.exp_le_exp] at hle
  rw [divergence_eq ht hc, divergence_eq ht hzp, hn, hs, Real.log_one]
  linarith [Real.log_le_sub_one_of_pos (total_pos hzp)]

private def peakGraph : Set (ℝ × Signal) :=
  {p | p ∈ Icc 0 1 ×ˢ outputs ∧ IsMaxOn (likelihood p.1) outputs p.2}

private lemma compact_peakGraph : IsCompact peakGraph := by
  apply (isCompact_Icc.prod compact_outputs).of_isClosed_subset
  · let C : Set (ℝ × Signal) := Icc 0 1 ×ˢ outputs
    let test (q : outputs) : Set (ℝ × Signal) :=
      {p ∈ C | likelihood p.1 q ≤ likelihood p.1 p.2}
    have he : peakGraph = ⋂ q : outputs, test q := by
      ext p
      rw [mem_iInter]
      constructor
      · intro h q
        exact ⟨h.1, h.2 q.property⟩
      · intro h
        exact ⟨(h ⟨leftDatum, left_mem⟩).1, fun q hq => (h ⟨q, hq⟩).2⟩
    rw [he]
    apply isClosed_iInter
    intro q
    apply (isCompact_Icc.prod compact_outputs).isClosed.isClosed_le
    · exact cont_likelihood.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, q.property⟩)
    · exact cont_likelihood
  · exact fun _ h => h.1

private def leftPeaks : Set ℝ :=
  Prod.fst '' (peakGraph ∩ {p | p.2 1 ≤ 2 * p.2 0})

private def rightPeaks : Set ℝ :=
  Prod.fst '' (peakGraph ∩ {p | 2 * p.2 0 ≤ p.2 1})

private lemma closed_leftPeaks : IsClosed leftPeaks := by
  exact ((compact_peakGraph.inter_right (isClosed_le (by fun_prop) (by fun_prop))).image
    continuous_fst).isClosed

private lemma closed_rightPeaks : IsClosed rightPeaks := by
  exact ((compact_peakGraph.inter_right (isClosed_le (by fun_prop) (by fun_prop))).image
    continuous_fst).isClosed

private lemma peak_cover : Icc (0 : ℝ) 1 ⊆ leftPeaks ∪ rightPeaks := by
  intro t ht
  obtain ⟨q, hq, hm⟩ := compact_outputs.exists_isMaxOn ⟨leftDatum, left_mem⟩
    (cont_likelihood.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨ht, hr⟩))
  have hpeak : (t, q) ∈ peakGraph := ⟨⟨ht, hq⟩, hm⟩
  rcases le_total (q 1) (2 * q 0) with h | h
  · exact Or.inl ⟨(t,q), ⟨hpeak, h⟩, rfl⟩
  · exact Or.inr ⟨(t,q), ⟨hpeak, h⟩, rfl⟩

private lemma zero_left : (0 : ℝ) ∈ leftPeaks := by
  have ht : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have he : datum 0 = leftDatum := by ext i; simp [datum]
  have hm : IsMaxOn (likelihood 0) outputs leftDatum := by
    simpa only [he] using datum_max ht (he.symm ▸ left_mem)
  refine ⟨(0,leftDatum), ⟨⟨⟨ht, left_mem⟩, hm⟩, ?_⟩, rfl⟩
  change (1/1000000 : ℝ) ≤ 2 * (1/2000)
  norm_num

private lemma one_right : (1 : ℝ) ∈ rightPeaks := by
  have ht : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have he : datum 1 = rightDatum := by ext i; simp [datum]
  have hm : IsMaxOn (likelihood 1) outputs rightDatum := by
    simpa only [he] using datum_max ht (he.symm ▸ right_mem)
  refine ⟨(1,rightDatum), ⟨⟨⟨ht, right_mem⟩, hm⟩, ?_⟩, rfl⟩
  change (2 * (1/1001000) : ℝ) ≤ 1998/1001000
  norm_num

private lemma common_peak : ∃ t : ℝ, t ∈ leftPeaks ∩ rightPeaks := by
  by_contra! h
  have hd : Disjoint leftPeaks rightPeaks := Set.disjoint_left.2 (fun t hl hr => h t ⟨hl, hr⟩)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).2
      _ _ closed_leftPeaks closed_rightPeaks peak_cover hd with hl | hr
  · exact Set.disjoint_left.mp hd (hl (by norm_num)) one_right
  · exact Set.disjoint_left.mp hd zero_left (hr (by norm_num))

/-- An interpolation of two exactly realizable, strictly positive data vectors
has two globally optimal nonnegative signals of length four. -/
private lemma not_unique :
    ¬ (∀ (n : ℕ) (y : Fin (n + 1) → ℝ), (∀ i, 0 ≤ y i) → 0 < y 0 →
      (minimizers y).Subsingleton) := by
  intro h
  obtain ⟨t, ⟨p, ⟨hp, hpLeft⟩, hpT⟩, ⟨r, ⟨hr, hrRight⟩, hrT⟩⟩ := common_peak
  rcases p with ⟨tp, q⟩
  rcases r with ⟨tr, u⟩
  change tp = t at hpT
  change tr = t at hrT
  subst tp
  subst tr
  rcases hp with ⟨⟨ht, hq⟩, hm⟩
  rcases hr with ⟨⟨_, hu⟩, hn⟩
  obtain ⟨x, hx, hxc⟩ := realize hq (positive_max ht hq hm 0)
  obtain ⟨z, hz, hzc⟩ := realize hu (positive_max ht hu hn 0)
  have he := h 3 (datum t) (fun i => (datum_pos ht i).le) (datum_pos ht 0)
    (realized_min ht hq hm hx hxc) (realized_min ht hu hn hz hzc)
  have hqu : q = u := hxc.symm.trans ((congrArg autoconvolution he).trans hzc)
  change q 1 ≤ 2 * q 0 at hpLeft
  change 2 * u 0 ≤ u 1 at hrRight
  rw [← hqu] at hrRight
  exact middle_not_max ht hq hm (le_antisymm hpLeft hrRight)

end OMA.S_arxiv_2302_12644

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_12644.main) := by
  exact OMA.S_arxiv_2302_12644.not_unique
