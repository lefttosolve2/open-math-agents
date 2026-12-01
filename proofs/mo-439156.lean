import OMAStatements.S_mo_439156

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace RankedGaps
open MeasureTheory OMA.S_mo_439156
open scoped BigOperators
variable {n : ℕ}

private theorem meas (α : Fin n → ℝ) : Measurable (density α) := by
  have hm : MeasurableSet (solid n) := by
    change MeasurableSet ({y : Point n | ∀ j, 0 ≤ y j} ∩ {y | ∑ j, y j ≤ 1})
    rw [Set.ofPred_forall]
    exact
      (MeasurableSet.iInter fun j : Fin n => measurableSet_le measurable_const
      (measurable_pi_apply j)).inter
      (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
  apply Measurable.indicator _ hm
  apply ENNReal.measurable_ofReal.comp
  unfold weight
  apply Finset.measurable_prod
  intro k _
  apply Measurable.pow_const
  unfold level
  apply Finset.measurable_sum
  intro j _
  split <;> fun_prop

private theorem normalizer (hn : 0 < n) (α : Point n) (ha : ∀ i, 1 ≤ α i) :
    0 < (total α).toReal := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let B := Set.Icc (0 : Point n) 1
  have upper (y : Point n) : density α y ≤ B.indicator (fun _ => (1 : ENNReal)) y := by
    by_cases h : y ∈ solid n
    swap; simp [density, h]
    have hB : y ∈ B := ⟨h.1, fun i =>
      (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2⟩
    simp only [density, Set.indicator_of_mem h, Set.indicator_of_mem hB]
    apply ENNReal.ofReal_le_one.mpr
    apply Finset.prod_le_one
    · intro i _
      exact Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => by
        split <;> first | exact div_nonneg (h.1 j) (by positivity) | rfl)) _
    · intro i _
      apply Real.rpow_le_one _ _ (sub_nonneg.mpr (ha i))
      · apply Finset.sum_nonneg
        intro j _
        split <;> first | exact div_nonneg (h.1 j) (by positivity) | rfl
      · refine (Finset.sum_le_sum (fun j _ => ?_)).trans h.2
        split
        · exact div_le_self (h.1 j) (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
        · exact h.1 j
  have ub := lintegral_mono (μ := volume) upper
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const] at ub
  have hfin : total α < ⊤ := by
    apply lt_of_le_of_lt ub
    simp [Real.volume_Icc_pi]
  apply ENNReal.toReal_pos _ hfin.ne
  intro hzero
  have ae := (lintegral_eq_zero_iff (meas α)).mp hzero
  let a : ℝ := 1/(4*n)
  have ap : 0 < a := by dsimp [a]; positivity
  let H := Set.Icc (fun _ : Fin n => a) (fun _ => 2*a)
  have hH : 0 < volume H := by
    rw [Real.volume_Icc_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (ENNReal.ofReal_pos.mpr (show 0 < 2*a-a by linarith)).ne'
  have active (y : Point n) (hy : y ∈ H) : 0 < density α y := by
    have hy' (j) : 0 < y j := ap.trans_le (hy.1 j)
    have hsolid : y ∈ solid n := by
      refine ⟨fun j => (hy' j).le, (Finset.sum_le_sum fun j _ => hy.2 j).trans ?_⟩
      simp [a]
      field_simp
      linarith
    rw [density, Set.indicator_of_mem hsolid, ENNReal.ofReal_pos]
    apply Finset.prod_pos
    intro i _
    apply Real.rpow_pos_of_pos
    apply lt_of_lt_of_le (b := y i / ((i.val : ℝ) + 1)) (div_pos (hy' i) (by positivity))
    unfold level
    simpa using Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin n =>
      if i ≤ j then y j / ((j.val : ℝ) + 1) else 0) (fun j _ => by split <;> first | exact div_nonneg (hy' j).le (by positivity) | rfl)
      (Finset.mem_univ i)
  have hnull : volume {y : Point n | density α y ≠ 0} = 0 := ae_iff.mp ae
  exact hH.ne' (measure_mono_null (fun y hy => (active y hy).ne') hnull)

private noncomputable def rates (I : Finset (Fin n)) (g q : ℝ) (i : Fin n) : ℝ :=
  (if i ∈ I then q else 1) / g

private theorem jacobian (r : Point n) (hr : ∀ j, 0 < r j) (α : Point n) :
    ENNReal.ofReal (∏ j, r j) * (∫⁻ y : Point n, density α (fun j => r j * y j)) =
      total α := by
  let L := Matrix.toLin' (Matrix.diagonal r)
  have hL : Measurable L := (LinearMap.continuous_on_pi _).measurable
  have eqn := Real.smul_map_diagonal_volume_pi (D := r)
    (by rw [Matrix.det_diagonal]; exact (Finset.prod_pos fun j _ => hr j).ne')
  unfold total
  conv_rhs => rw [← eqn]
  rw [lintegral_smul_measure, lintegral_map (meas α) hL, Matrix.det_diagonal,
    abs_of_pos (Finset.prod_pos fun j _ => hr j)]
  have diag (y : Point n) : L y = fun j => r j * y j := by
    funext j
    simp [L, Matrix.diagonal_toLin']
  simp [diag, smul_eq_mul]

private theorem small (α : Point n) (ha : ∀ i, 1 ≤ α i)
    (ε g q : ℝ) (hg : 0 < g) (hq : 1 ≤ q)
    (hrel : 1 + (q - 1) * ε = g) (hz : 0 < (total α).toReal) (k l : Fin n) :
    closeProb α ε k l ≤ g ^ (∑ i, α i) / q ^ (block k l).card := by
  classical
  let I := block k l
  let r := rates I g q
  let m := ∑ i, (α i - 1)
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr j : 0 < r j := by dsimp [r, rates]; split <;> positivity
  have hdet : ∏ i, r i = q ^ I.card / g^n := by
    simp [r, rates, Finset.prod_div_distrib]
  have point (y : Point n) :
      (if (n : ℝ) * gap y k l < ε * ∑ i, y i then density α y else 0) ≤
        ENNReal.ofReal (g ^ m) * density α (fun i => r i * y i) := by
    split_ifs with hgap
    swap; exact bot_le
    by_cases hy : y ∈ solid n
    swap; simp [density, hy]
    have yn := hy.1
    have submass : ∑ j ∈ I, y j ≤ n * gap y k l := by
      unfold gap
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      have hpos : 0 < (j.val : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, le_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_right hj (yn j)]
    have yp j : 0 ≤ r j * y j := mul_nonneg (hr j).le (yn j)
    have iden (i) : g * (r i * y i) = y i + (if i ∈ I then (q-1)*y i else 0) := by
      by_cases hi : i ∈ I
      · simp only [r, rates, if_pos hi]
        field_simp
        ring
      · simp [r, rates, hi, hg.ne']
    have hsolid : (fun j => r j * y j) ∈ solid n := by
      refine ⟨yp, ?_⟩
      apply (le_of_mul_le_mul_left (a := g) _ hg)
      rw [Finset.mul_sum, mul_one]
      simp_rw [iden]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      have hh := mul_le_mul_of_nonneg_left (submass.trans hgap.le) (sub_nonneg.mpr hq)
      nlinarith [mul_le_mul_of_nonneg_left hy.2 hg.le, congrArg (fun z : ℝ => z * ∑ j, y j) hrel]
    have scaled (i) : y i ≤ g * (r i * y i) := by
      rw [iden]
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (sub_nonneg.mpr hq) (yn i)
      · rfl
    have levnon (z : Point n) (hz' : ∀ i, 0 ≤ z i) (i) : 0 ≤ level z i := by
      apply Finset.sum_nonneg
      intro j _
      split
      · exact div_nonneg (hz' _) (by positivity)
      · rfl
    let z : Point n := fun j => r j * y j
    have hlev i : level y i ≤ g * level z i := by
      unfold level
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i ≤ j
      · simp only [if_pos h, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (scaled j) (by positivity)
      · simp [h]
    have hw : weight α y ≤ g ^ m * weight α z := by
      unfold weight
      rw [Real.rpow_sum_of_pos hg, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro j _; exact Real.rpow_nonneg (levnon y yn j) _
      · intro j _
        rw [← Real.mul_rpow hg.le (levnon z yp j)]
        exact Real.rpow_le_rpow (levnon y yn j) (hlev j) (sub_nonneg.mpr (ha j))
    simp only [density, Set.indicator_of_mem hy, Set.indicator_of_mem hsolid]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hg.le _)]
    exact ENNReal.ofReal_le_ofReal hw
  let J := ∏ j, r j
  have hJ : 0 < J := Finset.prod_pos fun j _ => hr j
  have whole := jacobian r hr α
  let M := ∫⁻ y : Point n, if (n : ℝ) * gap y k l < ε * ∑ i, y i then density α y else 0
  have hi : ENNReal.ofReal J * M ≤ ENNReal.ofReal (g ^ m) * total α := by
    have h := lintegral_mono (μ := volume) point
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
    calc
      _ ≤ ENNReal.ofReal J * _ := mul_le_mul_right h _
      _ = _ := by rw [mul_left_comm, whole]
  have nt : total α ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hz).2.ne
  have hi' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top nt) hi
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hg.le _)] at hi'
  change M.toReal / (total α).toReal ≤ _
  apply (div_le_iff₀ hz).2
  have hm : m + (n : ℝ) = ∑ i, α i := by simp [m, Finset.sum_sub_distrib]
  have powid : g^m * g^n = g^(∑ i, α i) := by
    rw [← Real.rpow_natCast g n, ← Real.rpow_add hg, hm]
  change (∏ i, r i) * _ ≤ _ at hi'
  rw [hdet] at hi'
  have hp : 0 < g^n := pow_pos hg _
  have hqq : 0 < q^I.card := pow_pos hq' _
  field_simp [hp.ne', hqq.ne'] at hi' ⊢
  nlinarith [congrArg (fun z : ℝ => z * (total α).toReal) powid]

private theorem row_sum (k : Fin n) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (∑ l ∈ Finset.Ioi k, t ^ (block k l).card) ≤ t * (1-t)⁻¹ := by
  let d (l : Fin n) := l.val - k.val - 1
  have inj : Set.InjOn d (↑(Finset.Ioi k) : Set (Fin n)) := by
    intro i hi j hj he
    have hi' : k.val < i.val := (show k < i from Finset.mem_Ioi.mp hi)
    have hj' : k.val < j.val := (show k < j from Finset.mem_Ioi.mp hj)
    apply Fin.ext
    dsimp [d] at he
    omega
  calc
    _ = ∑ l ∈ Finset.Ioi k, t * t^(d l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hkl : k.val < l.val := (show k < l from Finset.mem_Ioi.mp hl)
      have hd : (block k l).card = d l + 1 := by
        rw [block, Fin.card_Ico]
        dsimp [d]
        omega
      rw [hd, pow_succ, mul_comm]
    _ = t * ∑ j ∈ (Finset.Ioi k).image d, t^j := by
      rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      have h := hasSum_geometric_of_lt_one ht.le ht'
      exact (h.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq h.tsum_eq

theorem result : type_of% @OMA.S_mo_439156.main := by
  intro n hn α ha ε he
  have hz := normalizer hn α ha
  let A := ∑ i, α i
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA : 0 < A := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    exact npos.trans_le h
  let g := 1 + 1/A
  let q := 1 + 1/(A*ε)
  have hg : 0 < g := by dsimp [g]; positivity
  have hq : 1 < q := by dsimp [q]; linarith [show 0 < 1/(A*ε) by positivity]
  have hrel : 1 + (q-1)*ε = g := by dsimp [q,g]; field_simp; ring
  have powle : g^A ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hg, Real.exp_le_exp]
    have eqn : (g - 1) * A = 1 := by dsimp [g]; field_simp; ring
    exact (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hg) hA.le).trans_eq eqn
  have invpos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have invlt : q⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hq)).mpr hq
  have geometric : q⁻¹ * (1-q⁻¹)⁻¹ = A*ε := by
    dsimp [q]
    field_simp
    ring
  have row (k : Fin n) : (∑ l ∈ Finset.Ioi k, closeProb α ε k l) ≤ Real.exp 1 * (A*ε) := by
    calc
      _ ≤ ∑ l ∈ Finset.Ioi k, Real.exp 1 * (q⁻¹)^(block k l).card := by
        apply Finset.sum_le_sum
        intro l _
        have h := small α ha ε g q hg hq.le hrel hz k l
        simp only [div_eq_mul_inv, ← inv_pow] at h
        exact h.trans (mul_le_mul_of_nonneg_right powle (by positivity))
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← geometric]
        exact mul_le_mul_of_nonneg_left (row_sum k _ invpos invlt) (Real.exp_pos _).le
  apply (div_le_iff₀ (sq_pos_of_pos npos)).2
  calc
    _ ≤ ∑ _k : Fin n, Real.exp 1 * (A * ε) := Finset.sum_le_sum fun k _ => row k
    _ = _ := by simp [A]; field_simp

end RankedGaps

theorem OMA.solution : type_of% @OMA.S_mo_439156.main := RankedGaps.result
