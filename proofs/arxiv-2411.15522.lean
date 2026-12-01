import OMAStatements.S_arxiv_2411_15522
import Mathlib

open Set Filter
open scoped Topology ContDiff

namespace OMA.S_arxiv_2411_15522

set_option maxHeartbeats 2000000 in
lemma key_bound (K : ℝ) (hK : 16 ≤ K) (b : ℝ) (hb : 3 * K ^ 2 ≤ b)
    (n : ℤ) (f : ℝ → ℝ) (hp : Profile f) : K / 16 ≤ radialEnergy b n f := by
  obtain ⟨hf, h1, ε, hε, hz⟩ := hp
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hfc : Continuous f := hdiff.continuous
  set δ := min ε (1/2) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  set F : ℝ → ℝ := fun r => ((deriv f r)^2 + (b * r - n / max r δ)^2 * (f r)^2) * r with hFdef
  have hFc : Continuous F := by
    have h3 : Continuous (fun r : ℝ => (n:ℝ) / max r δ) :=
      continuous_const.div (continuous_id.max continuous_const)
        (fun r => ne_of_gt (lt_of_lt_of_le hδ (le_max_right _ _)))
    exact ((hcd.pow 2).add ((((continuous_const.mul continuous_id).sub h3).pow 2).mul
      (hfc.pow 2))).mul continuous_id
  have hE : radialEnergy b n f = ∫ r in (0:ℝ)..1, F r := by
    unfold radialEnergy
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    simp only [hFdef]
    by_cases h : r < δ
    · have : f r = 0 := hz r ⟨hr.1, le_trans h.le (min_le_left _ _)⟩
      simp [this]
    · rw [max_eq_left (not_lt.1 h)]
  have hF0 : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ F r := fun r hr => mul_nonneg (by positivity) hr.1
  have hsub : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ≤ 1 →
      ∫ r in a..c, F r ≤ ∫ r in (0:ℝ)..1, F r := by
    intro a c ha hac hc
    apply intervalIntegral.integral_mono_interval ha hac hc
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
      exact hF0 r ⟨hr.1.le, hr.2⟩
    · exact hFc.intervalIntegrable _ _
  have hkey : ∀ a c : ℝ, 1/2 ≤ a → a ≤ c → c ≤ 1 → ∀ ψ ψ' : ℝ → ℝ,
      (∀ x, HasDerivAt ψ (ψ' x) x) → Continuous ψ' → (∀ x ∈ Icc a c, ψ' x ≤ F x) →
      ψ c - ψ a ≤ radialEnergy b n f := by
    intro a c ha hac hc ψ ψ' hd hc' hle
    rw [hE, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc'.intervalIntegrable _ _)]
    exact (intervalIntegral.integral_mono_on hac (hc'.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _) hle).trans (hsub a c (by linarith) hac hc)
  have hFeq : ∀ r : ℝ, 1/2 ≤ r → F r = ((deriv f r)^2 + (b * r - n / r)^2 * (f r)^2) * r := by
    intro r hr
    simp only [hFdef]
    rw [max_eq_left (le_trans (min_le_right _ _) hr)]
  have hbr : ∀ r : ℝ, 1/2 ≤ r → ∀ u : ℝ,
      u ≤ (deriv f r)^2 + (b * r - n / r)^2 * (f r)^2 → u/2 ≤ F r := by
    intro r hr u hu
    rw [hFeq r hr]
    have h0 : 0 ≤ (deriv f r)^2 + (b * r - n / r)^2 * (f r)^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr h0]
  have hpot : ∀ r : ℝ, 1/2 ≤ r → r ≤ 1 → (b * r^2 - n)^2 ≤ (b * r - n / r)^2 := by
    intro r h1 h2
    have hr0 : 0 < r := by linarith
    have : b * r - n / r = (b * r^2 - n) / r := by field_simp
    rw [this, div_pow, le_div_iff₀ (by positivity)]
    have : r^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (b * r^2 - n)]
  have hKpos : 0 < K := by linarith
  -- H lemma
  have hH : ∀ a : ℝ, 1/2 ≤ a → a + 1/K ≤ 1 →
      (∀ r ∈ Icc a (a + 1/K), 3 * K / 2 ≤ |b * r^2 - n|) →
      K * (f (a + 1/K))^2 / 4 ≤ radialEnergy b n f := by
    intro a ha haK hgood
    set m := a + 1/(2*K) with hm
    have hK1 : 0 < 1/K := by positivity
    have := hkey a (a + 1/K) ha (by linarith) haK (fun r => (r - m) * K^2 * (f r)^2 / 2)
      (fun r => (K^2 * (f r)^2 + (r - m) * K^2 * (2 * f r * deriv f r)) / 2)
      (by
        intro x
        have h2 := (((hasDerivAt_id x).sub_const m).mul_const (K^2)).mul
          ((hdiff x).hasDerivAt.pow 2)
        have h3 := h2.div_const 2
        refine (h3 : HasDerivAt (fun r => (r - m) * K^2 * (f r)^2 / 2) _ x).congr_deriv ?_
        simp only [Pi.pow_apply, id]; ring)
      (by fun_prop)
      (by
        intro x hx
        apply hbr x (by linarith [hx.1])
        have hV := hpot x (by linarith [hx.1]) (by linarith [hx.2])
        have hg := hgood x hx
        have hg2 : (3 * K / 2)^2 ≤ (b * x^2 - n)^2 := by
          rw [sq_le_sq, abs_of_pos (by positivity)]; exact hg
        have hxm : (x - m)^2 * K^2 ≤ 1/4 := by
          have e1 : x - m ≤ 1/(2*K) := by rw [hm]; have := hx.2; field_simp at this ⊢; nlinarith
          have e2 : -(1/(2*K)) ≤ x - m := by rw [hm]; have := hx.1; field_simp; nlinarith
          have e3 : (x - m)^2 ≤ (1/(2*K))^2 := by
            rw [sq_le_sq]; rw [abs_le]; constructor <;> [skip; skip] <;> rw [abs_of_pos (by positivity)] <;> linarith
          calc (x - m)^2 * K^2 ≤ (1/(2*K))^2 * K^2 := by gcongr
            _ = 1/4 := by field_simp; ring
        set h := (x - m) * K^2
        have hh : h^2 ≤ K^2/4 := by
          have : h^2 = ((x - m)^2 * K^2) * K^2 := by simp only [h]; ring
          rw [this]; nlinarith [sq_nonneg K]
        have hVK : K^2 + h^2 ≤ (b * x - n / x)^2 := by nlinarith
        nlinarith [sq_nonneg (deriv f x - h * f x), mul_le_mul_of_nonneg_right hVK (sq_nonneg (f x))])
    have hc : a + 1/K - m = 1/(2*K) := by rw [hm]; field_simp; ring
    have ha' : a - m = -(1/(2*K)) := by rw [hm]; ring
    rw [hc, ha'] at this
    have e : 1/(2*K) * K^2 = K/2 := by field_simp
    have e' : -(1/(2*K)) * K^2 = -(K/2) := by rw [neg_mul, e]
    rw [e, e'] at this
    nlinarith [sq_nonneg (f a)]
  have hK1 : 1/K ≤ 1/16 := by rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
  have hKK : 1/K * K = 1 := by field_simp
  by_cases hA : ∀ r ∈ Icc (1 - 1/K) 1, 3 * K / 2 ≤ |b * r^2 - n|
  · have := hH (1 - 1/K) (by linarith) (by linarith) (by simpa using hA)
    simp only [sub_add_cancel, h1] at this
    linarith
  push Not at hA
  obtain ⟨s, hs, hs2⟩ := hA
  have hgood : ∀ r ∈ Icc (1 - 3/K) (1 - 3/K + 1/K), 3 * K / 2 ≤ |b * r^2 - n| := by
    intro r hr
    have e1 : 1/K ≤ s - r := by
      have : 3/K = 3 * (1/K) := by ring
      linarith [hr.2, hs.1]
    have e2 : 1 ≤ s + r := by
      have : 3/K = 3 * (1/K) := by ring
      linarith [hr.1, hs.1]
    have e3 : 3 * K ≤ b * (s^2 - r^2) := by
      have : s^2 - r^2 = (s - r) * (s + r) := by ring
      rw [this]
      have : 1/K ≤ (s - r) * (s + r) := by nlinarith [mul_le_mul e1 e2 zero_le_one (le_trans (by positivity) e1)]
      have hb0 : 0 ≤ b := by nlinarith
      calc 3 * K = 3 * K^2 * (1/K) := by field_simp
        _ ≤ b * (1/K) := by gcongr
        _ ≤ _ := by gcongr
    have := (abs_lt.1 hs2).2
    rw [abs_of_neg (by nlinarith)]
    nlinarith
  have hc1 : 1 - 3/K + 1/K = 1 - 2/K := by ring
  have e3K : 3/K = 3 * (1/K) := by ring
  have e2K : 2/K = 2 * (1/K) := by ring
  have hKinv : 0 < 1/K := by positivity
  have hHc := hH (1 - 3/K) (by linarith only [e3K, hK1]) (by rw [hc1, e2K]; linarith only [hKinv]) hgood
  rw [hc1] at hHc
  by_cases hfc2 : 1/4 ≤ (f (1 - 2/K))^2
  · nlinarith
  push Not at hfc2
  have hfl : f (1 - 2/K) < 1/2 := by
    by_contra hcon
    push Not at hcon
    nlinarith only [hcon, hfc2]
  set C := K / 4 with hC
  have h2K : 0 < 2/K := by positivity
  have hQ := hkey (1 - 2/K) 1 (by linarith only [e2K, hK1]) (by linarith only [h2K]) le_rfl
    (fun r => (2 * C * f r - C^2 * r) / 2) (fun r => (2 * C * deriv f r - C^2) / 2)
    (by
      intro x
      have h2 := ((((hdiff x).hasDerivAt.const_mul (2 * C)).sub
        ((hasDerivAt_id x).const_mul (C^2))).div_const 2)
      refine (h2 : HasDerivAt (fun r => (2 * C * f r - C^2 * r) / 2) _ x).congr_deriv ?_
      simp)
    (by fun_prop)
    (by
      intro x hx
      apply hbr x (by linarith only [hx.1, e2K, hK1])
      nlinarith [sq_nonneg (deriv f x - C), sq_nonneg ((b * x - n / x) * f x)])
  simp only [h1] at hQ
  have e : C^2 * (1 - (1 - 2/K)) / 2 = K / 16 := by rw [hC]; field_simp; ring
  nlinarith

end OMA.S_arxiv_2411_15522

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_15522.main := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨3 * (16 * |M| + 16)^2, fun b hb => ?_⟩
  have hP : OMA.S_arxiv_2411_15522.Profile (fun r => Real.smoothTransition (2 * r - 1)) := by
    refine ⟨?_, ?_, 1/2, by norm_num, ?_⟩
    · exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
    · exact Real.smoothTransition.one_of_one_le (by norm_num)
    · intro r hr
      exact Real.smoothTransition.zero_of_nonpos (by linarith [hr.2])
  have hK : (16:ℝ) ≤ 16 * |M| + 16 := by linarith [abs_nonneg M]
  have : (16 * |M| + 16) / 16 ≤ OMA.S_arxiv_2411_15522.diskGroundEnergy b := by
    refine le_csInf ?_ ?_
    · exact ⟨_, 0, _, hP, rfl⟩
    rintro y ⟨n, f, hp, rfl⟩
    exact OMA.S_arxiv_2411_15522.key_bound _ hK b hb n f hp
  linarith [le_abs_self M]
