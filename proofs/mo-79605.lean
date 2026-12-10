import OMAStatements.S_mo_79605
import Mathlib


theorem Y79605_order (ρ : ℂ) (hρ : riemannZeta ρ = 0) :
    ρ ≠ 1 ∧ ∃ m : ℕ, 0 < m ∧ analyticOrderAt riemannZeta ρ = m := by
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_one_ne_zero hρ
  refine ⟨hρ1, ?_⟩
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
    exact ENat.zero_ne_top
  have hne : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected analyticOn_riemannZeta
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (x := 2) (by norm_num) hρ1 h2
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  refine ⟨m, ?_, hm.symm⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exfalso
    have : analyticOrderAt riemannZeta ρ ≠ 0 := analyticOrderAt_ne_zero.2 ⟨hA, hρ⟩
    rw [← hm, h0] at this
    exact this rfl
  · exact h0

theorem Y79605_pow (ρ : ℂ) (m n : ℕ) :
    iteratedDeriv n (fun z : ℂ => (z - ρ) ^ m) ρ = if n = m then (m.factorial : ℂ) else 0 := by
  have := congrFun (iteratedDeriv_comp_sub_const (n := n) (s := ρ) (f := fun z : ℂ => z ^ m)) ρ
  simp only [sub_self] at this
  rw [this, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_79605.main := by
  intro ρ hρ
  obtain ⟨hρ1, m, hm0, hm⟩ := Y79605_order ρ hρ
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  obtain ⟨h, hhA, hh0, hev⟩ := (hA.analyticOrderAt_eq_natCast).1 hm
  set g : ℂ → ℂ := fun z => (h z)⁻¹ with hg
  have hgA : AnalyticAt ℂ g ρ := hhA.inv hh0
  set c : ℕ → ℂ := fun j => iteratedDeriv j g ρ / j.factorial with hc
  -- product identity near ρ
  have hprod : (riemannZeta * g) =ᶠ[nhds ρ] (fun z : ℂ => (z - ρ) ^ m) := by
    filter_upwards [hev, hhA.continuousAt.eventually_ne hh0] with z hz hz0
    simp only [Pi.mul_apply, hz, smul_eq_mul, hg]
    field_simp
  have hconv : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      OMA.S_mo_79605.zetaCoeff ρ k * c (n - k)) = if n = m then 1 else 0 := by
    intro n
    have hL := iteratedDeriv_mul (n := n) hA.contDiffAt hgA.contDiffAt
    rw [hprod.iteratedDeriv_eq n, Y79605_pow] at hL
    have hnf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hsum : (∑ k ∈ Finset.range (n + 1), OMA.S_mo_79605.zetaCoeff ρ k * c (n - k)) =
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i riemannZeta ρ *
          iteratedDeriv (n - i) g ρ) / n.factorial := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hfac : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hk1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hk2 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
      have hch : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      simp only [OMA.S_mo_79605.zetaCoeff, hc]
      rw [← hfac]
      field_simp
    rw [hsum, ← hL]
    split_ifs with hn
    · subst hn; field_simp
    · simp
  refine ⟨m, c, hm0, hm, ?_, ?_, hconv⟩
  · -- Laurent expansion
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hgA.eventually_analyticAt
    have hdiff : DifferentiableOn ℂ g (Metric.ball ρ ε) :=
      fun y hy => (hball hy).differentiableAt.differentiableWithinAt
    unfold OMA.S_mo_79605.IsLaurentExpansion
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds (Metric.ball_mem_nhds ρ hε),
      self_mem_nhdsWithin] with z hz hzb hzρ
    have hT := (Complex.hasSum_taylorSeries_on_ball hdiff hzb).div_const ((z - ρ) ^ m)
    have hzr : z - ρ ≠ 0 := sub_ne_zero.2 hzρ
    have hval : g z / (z - ρ) ^ m = (riemannZeta z)⁻¹ := by
      rw [hz, smul_eq_mul, mul_inv, hg]; field_simp
    rw [hval] at hT
    have hfun : (fun j : ℕ => c j * (z - ρ) ^ j / (z - ρ) ^ m) = (fun n : ℕ =>
        ((n.factorial : ℂ)⁻¹ • (z - ρ) ^ n • iteratedDeriv n g ρ) / (z - ρ) ^ m) := by
      funext j
      simp only [hc, smul_eq_mul]
      ring
    rw [hfun]
    exact hT
  · -- c 0
    have h1 := hconv m
    simp only [if_pos rfl] at h1
    rw [Finset.sum_range_succ, Nat.sub_self] at h1
    have hz : ∀ k ∈ Finset.range m, OMA.S_mo_79605.zetaCoeff ρ k * c (m - k) = 0 := by
      intro k hk
      have hle : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := le_of_eq hm.symm
      have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).1 hle k
        (Finset.mem_range.1 hk)
      simp [OMA.S_mo_79605.zetaCoeff, this]
    rw [Finset.sum_eq_zero hz, zero_add] at h1
    exact (eq_inv_of_mul_eq_one_right h1)
