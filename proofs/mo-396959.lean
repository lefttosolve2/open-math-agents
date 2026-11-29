import OMAStatements.S_mo_396959
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proof of mo-396959

We establish sharp two-sided bounds for the size-biased Laplace transform
`transform h s = (∑ i, h i * Real.exp (-s * h i)) / (∑ i, h i)` under `hasMean h μ`,
and prove that `s * worst m s → m * Real.exp (-1)` as `s → ∞`.
-/

open Filter Topology Finset
open OMA.S_mo_396959

private lemma lower_bound {m : ℕ} {h : Fin (m + 1) → ℝ} {μ s : ℝ}
    (hh : ∀ i, 0 < h i) (hmean : hasMean h μ) :
    Real.exp (-s * μ) ≤ transform h s := by
  have hsum_pos : 0 < ∑ i, h i := Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty
  rw [transform, le_div_iff₀ hsum_pos]
  have hterm : ∀ i : Fin (m + 1),
      Real.exp (-s * μ) * (h i + s * μ * h i - s * h i ^ 2) ≤ h i * Real.exp (-s * h i) := by
    intro i
    have hexp : s * μ - s * h i + 1 ≤ Real.exp (s * μ - s * h i) :=
      Real.add_one_le_exp (s * μ - s * h i)
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_nonneg (hh i).le (Real.exp_pos (-s * μ)).le)
    have hprod : h i * Real.exp (-s * μ) * Real.exp (s * μ - s * h i) =
        h i * Real.exp (-s * h i) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hprod] at hmul
    have hlhs : Real.exp (-s * μ) * (h i + s * μ * h i - s * h i ^ 2) =
        h i * Real.exp (-s * μ) * (s * μ - s * h i + 1) := by ring
    linarith
  calc
    Real.exp (-s * μ) * ∑ i, h i
        = ∑ i, Real.exp (-s * μ) * (h i + s * μ * h i - s * h i ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
          have hm : ∑ i, h i ^ 2 = μ * ∑ i, h i := hmean
          rw [hm]
          ring
    _ ≤ ∑ i, h i * Real.exp (-s * h i) := Finset.sum_le_sum fun i _ => hterm i

private lemma upper_bound {m : ℕ} {h : Fin (m + 1) → ℝ} {μ s : ℝ}
    (hh : ∀ i, 0 < h i) (hmean : hasMean h μ) (hμ : 0 < μ) (hs : 0 < s) :
    transform h s ≤ Real.exp (-s * μ) + (m : ℝ) * Real.exp (-1) / (s * μ) := by
  have hsum_pos : 0 < ∑ i, h i := Finset.sum_pos (fun i _ => hh i) Finset.univ_nonempty
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have hμ_le : μ ≤ h i₀ := by
    have hsq : ∑ i, h i ^ 2 ≤ h i₀ * ∑ i, h i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (hh i).le
    have hm : μ * ∑ i, h i ≤ h i₀ * ∑ i, h i := hmean ▸ hsq
    exact le_of_mul_le_mul_right hm hsum_pos
  have hi₀_le_sum : h i₀ ≤ ∑ i, h i :=
    Finset.single_le_sum (fun i _ => (hh i).le) (Finset.mem_univ i₀)
  have hμ_le_sum : μ ≤ ∑ i, h i := hμ_le.trans hi₀_le_sum
  have hterm : ∀ i : Fin (m + 1), h i * Real.exp (-s * h i) ≤ Real.exp (-1) / s := by
    intro i
    rw [le_div_iff₀ hs]
    have hexp : s * h i - 1 + 1 ≤ Real.exp (s * h i - 1) := Real.add_one_le_exp (s * h i - 1)
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-s * h i)).le
    have hprod : Real.exp (s * h i - 1) * Real.exp (-s * h i) = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod] at hmul
    linarith
  have hsplit : ∑ i, h i * Real.exp (-s * h i) =
      h i₀ * Real.exp (-s * h i₀) + ∑ i ∈ Finset.univ.erase i₀, h i * Real.exp (-s * h i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have htail : ∑ i ∈ Finset.univ.erase i₀, h i * Real.exp (-s * h i) ≤
      (m : ℝ) * (Real.exp (-1) / s) := by
    calc
      ∑ i ∈ Finset.univ.erase i₀, h i * Real.exp (-s * h i)
          ≤ ∑ _i ∈ Finset.univ.erase i₀, (Real.exp (-1) / s) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = ((Finset.univ.erase i₀).card : ℝ) * (Real.exp (-1) / s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (m : ℝ) * (Real.exp (-1) / s) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  rw [transform, hsplit, add_div]
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ hsum_pos]
    have hexp_le : Real.exp (-s * h i₀) ≤ Real.exp (-s * μ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      h i₀ * Real.exp (-s * h i₀)
          ≤ h i₀ * Real.exp (-s * μ) :=
            mul_le_mul_of_nonneg_left hexp_le (hh i₀).le
      _ ≤ Real.exp (-s * μ) * ∑ i, h i := by
            nlinarith [Real.exp_pos (-s * μ)]
  · calc
      (∑ i ∈ Finset.univ.erase i₀, h i * Real.exp (-s * h i)) / (∑ i, h i)
          ≤ ((m : ℝ) * (Real.exp (-1) / s)) / (∑ i, h i) :=
            div_le_div_of_nonneg_right htail hsum_pos.le
      _ ≤ ((m : ℝ) * (Real.exp (-1) / s)) / μ :=
            div_le_div_of_nonneg_left (by positivity) hμ hμ_le_sum
      _ = (m : ℝ) * Real.exp (-1) / (s * μ) := by ring

private lemma worst_bddAbove (m : ℕ) {s : ℝ} (hs : 0 < s) :
    BddAbove {v : ℝ | ∃ h : Fin (m + 1) → ℝ,
      (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v = transform h s} := by
  refine ⟨Real.exp (-s) + (m : ℝ) * Real.exp (-1) / s, ?_⟩
  rintro v ⟨h, hh, hmean, rfl⟩
  have hup := upper_bound hh hmean zero_lt_one hs
  simpa only [mul_one] using hup

private lemma worst_nonempty (m : ℕ) (s : ℝ) :
    {v : ℝ | ∃ h : Fin (m + 1) → ℝ,
      (∀ i, 0 < h i) ∧ hasMean h 1 ∧ v = transform h s}.Nonempty :=
  ⟨transform (fun _ => 1) s, fun _ => 1, fun _ => zero_lt_one, by simp [hasMean], rfl⟩

private lemma tendsto_worst (m : ℕ) :
    Tendsto (fun s => s * worst m s) atTop (𝓝 ((m : ℝ) * Real.exp (-1))) := by
  let lo : ℝ → ℝ := fun s =>
    (m : ℝ) * Real.exp (-1) /
      ((1 + Real.sqrt (1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s))) / 2 + (m : ℝ) / s)
  let hi : ℝ → ℝ := fun s => s * Real.exp (-s) + (m : ℝ) * Real.exp (-1)
  have hhi : Tendsto hi atTop (𝓝 ((m : ℝ) * Real.exp (-1))) := by
    have h0 : Tendsto (fun s : ℝ => s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hlo : Tendsto lo atTop (𝓝 ((m : ℝ) * Real.exp (-1))) := by
    have hinv : Tendsto (fun s : ℝ => (1 : ℝ) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hd : Tendsto (fun s : ℝ => 1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun s : ℝ => 1 - 1 / s) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      have h2 : Tendsto (fun s : ℝ => 4 * (m : ℝ) * (1 / s) * (1 - 1 / s)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul hinv).mul h1
      simpa using tendsto_const_nhds.add h2
    have hsqrt : Tendsto (fun s : ℝ => Real.sqrt (1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hd)
    have hh0 : Tendsto (fun s : ℝ => (1 + Real.sqrt (1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s))) / 2)
        atTop (𝓝 1) := by
      have hnum : Tendsto (fun s : ℝ => 1 + Real.sqrt (1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s)))
          atTop (𝓝 (1 + 1)) := tendsto_const_nhds.add hsqrt
      simpa only [show (1 + 1 : ℝ) / 2 = 1 by norm_num] using hnum.div_const 2
    have hms : Tendsto (fun s : ℝ => (m : ℝ) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun s : ℝ =>
        (1 + Real.sqrt (1 + 4 * (m : ℝ) * (1 / s) * (1 - 1 / s))) / 2 + (m : ℝ) / s)
        atTop (𝓝 1) := by
      simpa only [add_zero] using hh0.add hms
    have hdiv := (tendsto_const_nhds (x := (m : ℝ) * Real.exp (-1))).div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs2
    have hs : 0 < s := by linarith
    set a : ℝ := 1 / s
    have ha_pos : 0 < a := div_pos one_pos hs
    have ha_le : a ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1a_pos : 0 < 1 - a := by linarith
    set d : ℝ := 1 + 4 * (m : ℝ) * a * (1 - a)
    have hd_ge : 1 ≤ d := by
      have : 0 ≤ 4 * (m : ℝ) * a * (1 - a) := by positivity
      linarith
    have hd_nonneg : 0 ≤ d := by linarith
    set h₀ : ℝ := (1 + Real.sqrt d) / 2
    have hh0_pos : 0 < h₀ := by
      dsimp only [h₀]
      linarith [Real.sqrt_nonneg d]
    have hquad : h₀ ^ 2 - h₀ = (m : ℝ) * a * (1 - a) := by
      have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_nonneg
      dsimp only [h₀]
      nlinarith [hsq]
    let h : Fin (m + 1) → ℝ := fun i => if i = 0 then h₀ else a
    have hh_pos : ∀ i, 0 < h i := by
      intro i
      by_cases hi : i = 0
      · simp [h, hi, hh0_pos]
      · simp [h, hi, ha_pos]
    have hcard : ((Finset.univ.erase (0 : Fin (m + 1))).card : ℝ) = (m : ℝ) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1)))]
    have hsum1 : ∑ i, h i = h₀ + (m : ℝ) * a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have h0 : h 0 = h₀ := by simp [h]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i = (m : ℝ) * a := by
        calc
          ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i
              = ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), a := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp [h, Finset.ne_of_mem_erase hi]
          _ = (m : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [h0, hrest]
    have hsum2 : ∑ i, h i ^ 2 = h₀ ^ 2 + (m : ℝ) * a ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have h0 : h 0 ^ 2 = h₀ ^ 2 := by simp [h]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i ^ 2 = (m : ℝ) * a ^ 2 := by
        calc
          ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i ^ 2
              = ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), a ^ 2 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp [h, Finset.ne_of_mem_erase hi]
          _ = (m : ℝ) * a ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [h0, hrest]
    have hmean : hasMean h 1 := by
      rw [hasMean, hsum1, hsum2]
      linarith
    have hnum_ge : (m : ℝ) * a * Real.exp (-1) ≤ ∑ i, h i * Real.exp (-s * h i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have h0_nonneg : 0 ≤ h 0 * Real.exp (-s * h 0) :=
        mul_nonneg (hh_pos 0).le (Real.exp_pos _).le
      have hsa : -s * a = -1 := by
        dsimp only [a]
        field_simp [hs.ne']
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i * Real.exp (-s * h i) =
          (m : ℝ) * a * Real.exp (-1) := by
        calc
          ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), h i * Real.exp (-s * h i)
              = ∑ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), (a * Real.exp (-1)) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp [h, Finset.ne_of_mem_erase hi, hsa]
          _ = (m : ℝ) * a * Real.exp (-1) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
      linarith
    have htr_le : transform h s ≤ worst m s :=
      le_csSup (worst_bddAbove m hs) ⟨h, hh_pos, hmean, rfl⟩
    have hden_pos : 0 < h₀ + (m : ℝ) * a := by positivity
    have hlo_le_tr : lo s ≤ s * transform h s := by
      have hma : (m : ℝ) * a = (m : ℝ) / s := by dsimp only [a]; ring
      have hlo_eq : lo s = (m : ℝ) * Real.exp (-1) / (h₀ + (m : ℝ) * a) := by
        dsimp only [lo, h₀, d]
        rw [hma]
      rw [hlo_eq, transform, hsum1, ← mul_div_assoc s, div_le_div_iff_of_pos_right hden_pos]
      have hsa1 : s * ((m : ℝ) * a * Real.exp (-1)) = (m : ℝ) * Real.exp (-1) := by
        dsimp only [a]
        field_simp [hs.ne']
      calc
        (m : ℝ) * Real.exp (-1) = s * ((m : ℝ) * a * Real.exp (-1)) := hsa1.symm
        _ ≤ s * ∑ i, h i * Real.exp (-s * h i) := mul_le_mul_of_nonneg_left hnum_ge hs.le
    exact hlo_le_tr.trans (mul_le_mul_of_nonneg_left htr_le hs.le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hw_le : worst m s ≤ Real.exp (-s) + (m : ℝ) * Real.exp (-1) / s := by
      refine csSup_le (worst_nonempty m s) ?_
      rintro v ⟨h, hh, hmean, rfl⟩
      have hup := upper_bound hh hmean zero_lt_one hs
      simpa only [mul_one] using hup
    calc
      s * worst m s ≤ s * (Real.exp (-s) + (m : ℝ) * Real.exp (-1) / s) :=
        mul_le_mul_of_nonneg_left hw_le hs.le
      _ = hi s := by
        dsimp only [hi]
        rw [mul_add, mul_div_cancel₀ _ hs.ne']

theorem OMA.solution : type_of% @OMA.S_mo_396959.main := by
  refine ⟨?_, tendsto_worst⟩
  intro m h μ s hh hmean hμ hs
  exact ⟨lower_bound hh hmean, upper_bound hh hmean hμ hs⟩
