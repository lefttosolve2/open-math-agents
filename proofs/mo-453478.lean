import OMAStatements.S_mo_453478
import Mathlib

namespace OMA.X_mo_453478

open OMA.S_mo_453478 MeasureTheory ProbabilityTheory Filter
open scoped NNReal

lemma sg_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c c' : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (hc : c ≤ c') : HasSubgaussianMGF X c' μ :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 (by
    have : (c : ℝ) ≤ c' := hc
    nlinarith [sq_nonneg t]))⟩

lemma weight_le {n : ℕ} (S T : Cut n) (e : Edge n) : weight S T e ≤ 2 := by
  unfold weight
  split_ifs <;> norm_num

lemma card_edge (n : ℕ) : Fintype.card (Edge n) ≤ (n + 1) ^ 2 := by
  calc Fintype.card (Edge n) ≤ Fintype.card (Fin (n + 1) × Fin (n + 1)) := Fintype.card_subtype_le _
    _ = (n + 1) ^ 2 := by simp [sq]

lemma card_edge_pos (n : ℕ) : 0 < Fintype.card (Edge n) :=
  Fintype.card_pos_iff.2 ⟨⟨((0 : Fin (n + 1)), (0 : Fin (n + 1))), le_refl _⟩⟩

lemma tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (X : Edge n → Ω → ℝ) (m : ℝ) (hind : iIndepFun X μ) (hmeas : ∀ e, Measurable (X e))
    (hb : ∀ e, ∀ᵐ ω ∂μ, X e ω ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ e, ∫ ω, X e ω ∂μ = m)
    (S T : Cut n) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |centeredCut X m S T ω|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) := by
  have hsg : ∀ e, HasSubgaussianMGF (fun ω => (weight S T e : ℝ) * (X e ω - m)) 1 μ := by
    intro e
    have h0 := hasSubgaussianMGF_of_mem_Icc (hmeas e).aemeasurable (hb e)
    rw [hm e] at h0
    have h1 := h0.const_mul (weight S T e : ℝ)
    refine sg_mono h1 ?_
    have hw : (weight S T e : ℝ) ≤ 2 := by exact_mod_cast weight_le S T e
    have hw0 : (0 : ℝ) ≤ weight S T e := Nat.cast_nonneg _
    have ha : (⟨(weight S T e : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≤ 4 := by
      show (weight S T e : ℝ) ^ 2 ≤ ((4 : ℝ≥0) : ℝ)
      norm_num
      nlinarith
    have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (4 : ℝ≥0)⁻¹ := by
      rw [sub_zero, nnnorm_one]
      norm_num
    rw [hc]
    calc _ ≤ (4 : ℝ≥0) * 4⁻¹ := mul_le_mul_left ha _
      _ = 1 := by norm_num
  have hind' : iIndepFun (fun e ω => (weight S T e : ℝ) * (X e ω - m)) μ :=
    hind.comp (fun e x => (weight S T e : ℝ) * (x - m)) (fun e => by fun_prop)
  have hindn : iIndepFun (fun e ω => -((weight S T e : ℝ) * (X e ω - m))) μ :=
    hind.comp (fun e x => -((weight S T e : ℝ) * (x - m))) (fun e => by fun_prop)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ) (fun e _ => hsg e)
  have hsumn := HasSubgaussianMGF.sum_of_iIndepFun hindn (s := Finset.univ) (fun e _ => (hsg e).neg)
  have hp := hsum.measure_ge_le hδ
  have hpn := hsumn.measure_ge_le hδ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hp hpn
  have hN : (Fintype.card (Edge n) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by exact_mod_cast card_edge n
  have hN0 : (0 : ℝ) < Fintype.card (Edge n) := by exact_mod_cast card_edge_pos n
  have hbound : Real.exp (-δ ^ 2 / (2 * (Fintype.card (Edge n) : ℝ))) ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
  have hsub : {ω | δ ≤ |centeredCut X m S T ω|} ⊆
      {ω | δ ≤ ∑ e, (weight S T e : ℝ) * (X e ω - m)} ∪
        {ω | δ ≤ ∑ e, -((weight S T e : ℝ) * (X e ω - m))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rw [Finset.sum_neg_distrib]
    unfold centeredCut at hω
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc μ.real {ω | δ ≤ |centeredCut X m S T ω|}
      ≤ μ.real ({ω | δ ≤ ∑ e, (weight S T e : ℝ) * (X e ω - m)} ∪
        {ω | δ ≤ ∑ e, -((weight S T e : ℝ) * (X e ω - m))}) := measureReal_mono hsub
    _ ≤ μ.real {ω | δ ≤ ∑ e, (weight S T e : ℝ) * (X e ω - m)} +
        μ.real {ω | δ ≤ ∑ e, -((weight S T e : ℝ) * (X e ω - m))} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-δ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) := by
        have a1 := hp.trans hbound
        have a2 := hpn.trans hbound
        push_cast at a1 a2
        linarith

lemma summ (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => (4 : ℝ) ^ (n + 1) *
      (2 * Real.exp (-(ε * ((n : ℝ) + 1) ^ 2) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)))) := by
  set a : ℝ := Real.log 4 + 1
  set M : ℝ := a ^ 2 / (2 * ε ^ 2)
  have hg : Summable (fun n : ℕ => 2 * Real.exp M * Real.exp (-1) * Real.exp (-1) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (by have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
          rwa [Real.exp_zero] at this)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx0 : 0 < x := by positivity
  have h4 : (4 : ℝ) ^ (n + 1) = Real.exp (x * Real.log 4) := by
    rw [hx, ← Real.exp_log (show (0 : ℝ) < 4 ^ (n + 1) by positivity), Real.log_pow]
    push_cast; ring_nf
  have hq : (ε * x ^ 2) ^ 2 / (2 * x ^ 2) = ε ^ 2 * x ^ 2 / 2 := by
    field_simp
  have hgeo : Real.exp M * Real.exp (-1) * Real.exp (-1) ^ n = Real.exp (M - x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hx]; ring_nf
  have key : x * Real.log 4 - ε ^ 2 * x ^ 2 / 2 ≤ M - x := by
    have : a * x - ε ^ 2 * x ^ 2 / 2 ≤ M := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (ε ^ 2 * x - a)]
    simp only [a] at this
    linarith
  rw [h4, neg_div, hq, mul_assoc 2, mul_assoc 2, hgeo]
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  linarith

end OMA.X_mo_453478

open OMA.S_mo_453478 OMA.X_mo_453478 MeasureTheory ProbabilityTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_453478.main := by
  intro Ω _ μ _ X m _ hind hmeas hb hm
  let Ev : ℕ → ℕ → Set Ω := fun k n =>
    {ω | ∃ S T : Cut n, 1 / ((k : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 ≤ |centeredCut (X n) m S T ω|}
  have hfin : ∀ k, ∑' n, μ (Ev k n) ≠ ⊤ := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hεdef
    have hε : 0 < ε := by positivity
    set f : ℕ → ℝ := fun n => (4 : ℝ) ^ (n + 1) *
      (2 * Real.exp (-(ε * ((n : ℝ) + 1) ^ 2) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2))) with hf
    have hle : ∀ n, μ (Ev k n) ≤ ENNReal.ofReal (f n) := by
      intro n
      have hsub : Ev k n ⊆ ⋃ p : Cut n × Cut n,
          {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |centeredCut (X n) m p.1 p.2 ω|} := by
        rintro ω ⟨S, T, h⟩
        exact Set.mem_iUnion.2 ⟨(S, T), h⟩
      have hδ : 0 ≤ ε * ((n : ℝ) + 1) ^ 2 := by positivity
      calc μ (Ev k n) ≤ ∑ p : Cut n × Cut n,
            μ {ω | ε * ((n : ℝ) + 1) ^ 2 ≤ |centeredCut (X n) m p.1 p.2 ω|} :=
            (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
        _ ≤ ∑ _p : Cut n × Cut n, ENNReal.ofReal
              (2 * Real.exp (-(ε * ((n : ℝ) + 1) ^ 2) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal
              (tail μ (X n) m (hind n) (hmeas n) (hb n) (hm n) p.1 p.2 hδ)
        _ = ENNReal.ofReal (f n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf]
            simp only
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [show (4 : ℝ) ^ (n + 1) = ((2 ^ (n + 1) * 2 ^ (n + 1) : ℕ) : ℝ) by
              push_cast; rw [← mul_pow]; norm_num]
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
    have hs := summ ε hε
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, f n)) ?_
    calc ∑' n, μ (Ev k n) ≤ ∑' n, ENNReal.ofReal (f n) := ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' n, f n) := (ENNReal.ofReal_tsum_of_nonneg hf0 hs).symm
  have hae : ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, ω ∉ Ev k n :=
    ae_all_iff.2 fun k => ae_eventually_notMem (hfin k)
  filter_upwards [hae] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn S T
  by_contra hc
  push Not at hc
  refine hn ⟨S, T, le_trans ?_ hc⟩
  have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith
