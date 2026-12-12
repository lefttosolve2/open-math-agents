import OMAStatements.S_mo_215054
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_215054 Set
namespace Proof_S_mo_215054

private lemma cutoff {f g : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → g t + f t ^ 2 ≤ B) (a l u : ℝ)
    (hl : 0 < l) (hlu : l < u) (ha : a - 1/4 ≤ l) (hb : u ≤ a + 1/4) :
    (u-a)^2 * f u - (l-a)^2 * f l ≤ (1+B/16) * (u-l) := by
  let F (t : ℝ) := (t-a)^2 * f t
  let D (t : ℝ) := 2 * (t-a) * f t + (t-a)^2 * g t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (D t) t := by
    simpa [F, D] using! (((hasDerivAt_id' t).sub_const a).pow 2).mul (hf t ht)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D hlu
    (fun t ht => (hd t (hl.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hl.trans ht.1))
  have hsq : (t-a)^2 ≤ 1/16 := by
    nlinarith [mul_nonneg (show 0 ≤ t-a+1/4 by linarith [ht.1])
      (show 0 ≤ 1/4-(t-a) by linarith [ht.2])]
  have hD : D t ≤ 1+B/16 := by
    unfold D
    nlinarith only [sq_nonneg (1 - (t-a)*f t), mul_le_mul_of_nonneg_left
      (hg t (hl.trans ht.1)) (sq_nonneg (t-a)), mul_le_mul_of_nonneg_right hsq hB]
  rw [he, div_le_iff₀ (sub_pos.mpr hlu)] at hD
  exact hD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : ℝ} {S R : ℝ → Op E}

private lemma test (hB : 0 ≤ B) (h : Riccati B S R) {r : ℝ} (hr : 1/2 ≤ r)
    (x : E) (hx : ‖x‖ = 1) : |inner ℝ (S r x) x| ≤ 4 + B/4 := by
  let f (t : ℝ) := inner ℝ (S t x) x
  let g (t : ℝ) := -‖S t x‖^2 - inner ℝ (R t x) x
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hs : inner ℝ (S t (S t x)) x = inner ℝ (S t x) (S t x) := h.symm t ht (S t x) x
    simpa [f, g, inner_sub_left, inner_neg_left, hs, real_inner_self_eq_norm_sq] using
      (h.equation t ht x).inner ℝ (hasDerivAt_const t x)
  have hg (t : ℝ) (ht : 0 < t) : g t + f t ^ 2 ≤ B := by
    have hk := h.lower t ht x
    rw [hx] at hk
    have he := abs_real_inner_le_norm (S t x) x
    rw [hx, mul_one] at he
    have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hsq
    unfold g f
    linarith
  have h1 := cutoff hB hf hg (r-1/4) (r-1/4) r (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h2 := cutoff hB hf hg (r+1/4) r (r+1/4) (by linarith) (by linarith)
    (by linarith) (by linarith)
  change |f r| ≤ _
  rw [abs_le]
  constructor <;> linarith

private lemma shape (hB : 0 ≤ B) (h : Riccati B S R) {r : ℝ} (hr : 1/2 ≤ r) :
    ‖S r‖ ≤ 4 + B/4 := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (h.symm r (by linarith))]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]
    positivity
  let y := ‖x‖⁻¹ • x
  have hn := norm_ne_zero_iff.mpr hx
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hn]
  rw [← (S r).rayleigh_smul x (inv_ne_zero hn)]
  change |(S r).rayleighQuotient y| ≤ _
  simpa [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hy]
    using test hB h hr y hy

private lemma detour (hperp : Perpendiculars E) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ V : ℝ → E, ContDiff ℝ 1 V ∧ V 0 = x ∧ V 1 = y ∧
      (∀ t ∈ Icc (0:ℝ) 1, V t ≠ 0) ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖deriv V t‖ ≤ 3) := by
  by_cases h : y = -x
  · subst y
    obtain ⟨z, hz, hzx⟩ := hperp x hx
    let V (t : ℝ) := (1-2*t) • x + (t*(1-t)) • z
    refine ⟨V, by unfold V; fun_prop, by simp [V], by norm_num [V], ?_, ?_⟩
    · intro t _ he
      have hh := congrArg (fun u => inner ℝ u x) he
      simp only [V, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
        hzx, inner_zero_left] at hh
      have ht : t = 1/2 := by linarith
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
      rw [ht] at he
      norm_num [V, smul_eq_zero, hz0] at he
    · intro t ht
      have hi := hasDerivAt_id' t
      have hd : HasDerivAt V ((-2:ℝ) • x + (1-2*t) • z) t := by
        have e := (((hi.const_mul 2).const_sub 1).smul_const x).add
          ((hi.mul (hi.const_sub 1)).smul_const z)
        simpa only [mul_one, show 1*(1-t) + t*(-1) = 1-2*t by ring] using! e
      rw [hd.deriv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hx, hz, Real.norm_eq_abs, Real.norm_eq_abs]
      have hb : |1 - 2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      norm_num
      linarith
  · let V (t : ℝ) := (1-t) • x + t • y
    refine ⟨V, by unfold V; fun_prop, by simp [V], by simp [V], ?_, ?_⟩
    · intro t ht he
      have heq : t • y = -((1-t) • x) := eq_neg_of_add_eq_zero_right he
      have hh := congrArg norm heq
      rw [norm_smul, norm_neg, norm_smul, hx, hy, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hh
      have ht' : t = 1-t := by linarith
      have ht0 : t ≠ 0 := by linarith
      rw [← ht', ← smul_neg] at heq
      have he' := congrArg (fun v : E => t⁻¹ • v) heq
      exact h (by simpa only [inv_smul_smul₀ ht0] using he')
    · intro t _
      have hi := hasDerivAt_id' t
      have hd : HasDerivAt V ((-1:ℝ) • x + (1:ℝ) • y) t :=
        ((hi.const_sub 1).smul_const x).add (hi.smul_const y)
      rw [hd.deriv]
      exact (norm_add_le _ _).trans (by norm_num [hx, hy])

private lemma lift {T : Type} [MetricSpace T] {e : ℝ → E → T} {d C : ℝ}
    (hd : 0 ≤ d) (hb : SasakiFrame d e)
    {V : ℝ → E} (hV : ContDiff ℝ 1 V)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, V t ≠ 0)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv V t‖ ≤ C) : dist (e 0 (V 0)) (e 1 (V 1)) ≤ d + C := by
  have hc : Continuous (fun t => Real.sqrt (d^2 + ‖deriv V t‖^2)) :=
    (continuous_const.add ((hV.continuous_deriv le_rfl).norm.pow 2)).sqrt
  apply (hb V hV hn).trans
  have hi : (∫ t in (0:ℝ)..1, Real.sqrt (d^2 + ‖deriv V t‖^2)) ≤
      ∫ _t in (0:ℝ)..1, d + C := by
    apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
      intervalIntegrable_const
    intro t ht
    have hl := hv t ht
    have hC := (norm_nonneg _).trans hl
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg hd hC, by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl 2]⟩
  simpa using hi

end Proof_S_mo_215054
open Proof_S_mo_215054

theorem OMA.solution : type_of% @OMA.S_mo_215054.main := by
  refine ⟨fun _ _ _ _ hB _ _ h _ hr => shape hB h hr, ?_, ?_⟩
  · intro F M T _ _ _ _ B hB hp p N hs x y hx hy
    obtain ⟨γ,e,W,h0,h1,hγ,hb,hW,hw⟩ := hs x y hx hy
    obtain ⟨hxW,hxN⟩ := hW 0 (left_mem_Icc.mpr zero_le_one) (by rw [h0]; linarith)
    obtain ⟨hyW,hyN⟩ := hW 1 (right_mem_Icc.mpr zero_le_one) (by rw [h1]; linarith)
    rw [h0] at hxN
    rw [h1] at hyN
    rw [← hxN, ← hyN]
    have hd := dist_nonneg (x := x) (y := y)
    by_cases hsmall : dist x y < 1/2
    · have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1/2 ≤ dist p (γ t) := by
        have ht' := mul_le_of_le_one_left hd ht.2
        have htri := dist_triangle p (γ t) x
        rw [dist_comm (γ t) x, hγ t ht] at htri
        linarith
      obtain ⟨hc, hw'⟩ := hw (fun t ht => lt_of_lt_of_le (by norm_num) (hr t ht))
      have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : W t ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [(hW t ht (lt_of_lt_of_le (by norm_num) (hr t ht))).1]; norm_num)
      have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
          ‖deriv W t‖ ≤ (4+B/4)*dist x y := by
        obtain ⟨S, R, v, h, hv, he⟩ := hw' t ht
        rw [he, norm_neg]
        apply ((S _).le_opNorm v).trans
        rw [hv]
        exact mul_le_mul_of_nonneg_right (shape hB h (hr t ht)) hd
      apply (lift hd hb hc hn hv).trans
      linarith
    · obtain ⟨V,hc,h1,h2,hn,hv⟩ := detour hp _ _ hxW hyW
      rw [← h1, ← h2]
      apply (lift hd hb hc hn hv).trans
      nlinarith [mul_nonneg hB hd]
  · rintro ⟨V,hc,h0,h1,hn⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc
      (show (0:ℝ) ∈ Icc (V 0) (V 1) by rw [h0,h1]; constructor <;> norm_num)
    exact hn t ht he
