import OMAStatements.S_arxiv_1806_08497

/-!
Uses: #136893 — canonical statement by @ignaciobernardo.
Source: Mark Holmes and Edwin Perkins, On the range of lattice models in high
 dimensions — extended version, arXiv:1806.08497 (pure-birth Lemma 7.5 in the
 currently available extended PDF; the canonical statement calls it Lemma 9.1).
Journal version: Probability Theory and Related Fields 176 (2020), 941–1009,
DOI 10.1007/s00440-019-00933-1 (refereed journal).

All proof code below is newly written. The moment is a rescaled geometric
series, with the t = 0 case handled explicitly in the ratio bound. The shifted
law has exact tail (1-exp(-t))^m; comparison of exponential exponents gives
an explicit tail constant. This proves the complete explicit-law root, not
construction of a stochastic process or the lattice-model scaling claims.
-/

namespace OMA.Birth180608497

open OMA.S_arxiv_1806_08497

lemma ratio_bounds (t : ℝ) (ht : 0 < t) :
    0 < 1-Real.exp (-t) ∧ 1-Real.exp (-t) < 1 := by
  have he0 := Real.exp_pos (-t)
  have he1 := Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)
  constructor <;> linarith

lemma weighted_ratio (t l : ℝ) (ht : 0 ≤ t)
    (h : t=0 ∨ l < -Real.log (1-Real.exp (-t))) :
    0 ≤ Real.exp l*(1-Real.exp (-t)) ∧ Real.exp l*(1-Real.exp (-t)) < 1 := by
  by_cases hz : t=0
  · subst t
    simp
  · have hq := ratio_bounds t (lt_of_le_of_ne ht (Ne.symm hz))
    constructor
    · exact mul_nonneg (Real.exp_pos l).le hq.1.le
    · rw [show Real.exp l*(1-Real.exp (-t))=
          Real.exp (l+Real.log (1-Real.exp (-t))) by
            rw [Real.exp_add, Real.exp_log hq.1]]
      apply Real.exp_lt_one_iff.mpr
      have hl := h.resolve_left hz
      linarith

lemma weighted_term (t l : ℝ) (k : ℕ) :
    Real.exp (l*(k+1))*law t k=
      Real.exp (l-t)*(Real.exp l*(1-Real.exp (-t)))^k := by
  have hp : Real.exp (l*((k:ℝ)+1))=Real.exp l*(Real.exp l)^k := by
    rw [mul_add,mul_one,Real.exp_add,mul_comm l (k:ℝ),Real.exp_nat_mul]
    ring
  unfold law
  rw [hp,mul_pow,show l-t=l+(-t) by ring,Real.exp_add]
  ring

lemma denominator (t l : ℝ) :
    Real.exp (l-t)*(1+Real.exp (t-l)-Real.exp t)=
      1-Real.exp l*(1-Real.exp (-t)) := by
  have h1 : Real.exp (l-t)*Real.exp (t-l)=1 := by
    rw [← Real.exp_add,show l-t+(t-l)=0 by ring,Real.exp_zero]
  have h2 : Real.exp (l-t)*Real.exp t=Real.exp l := by
    rw [← Real.exp_add,sub_add_cancel]
  have h3 : Real.exp (l-t)=Real.exp l*Real.exp (-t) := by
    rw [sub_eq_add_neg,Real.exp_add]
  nlinarith

lemma moment (t l : ℝ) (ht : 0 ≤ t)
    (h : t=0 ∨ l < -Real.log (1-Real.exp (-t))) :
    HasSum (fun k : ℕ => Real.exp (l*(k+1))*law t k)
      (1+Real.exp (t-l)-Real.exp t)⁻¹ := by
  have hr := weighted_ratio t l ht h
  have hs := (hasSum_geometric_of_lt_one hr.1 hr.2).mul_left (Real.exp (l-t))
  have hv : Real.exp (l-t)*(1-Real.exp l*(1-Real.exp (-t)))⁻¹=
      (1+Real.exp (t-l)-Real.exp t)⁻¹ := by
    rw [← denominator t l,mul_inv_rev]
    calc
      _ = (1+Real.exp (t-l)-Real.exp t)⁻¹*
          (Real.exp (l-t)*(Real.exp (l-t))⁻¹) := by ring
      _ = _ := by simp [Real.exp_ne_zero]
  rw [hv] at hs
  apply hs.congr_fun
  intro k
  exact weighted_term t l k

lemma tail_sum (t : ℝ) (ht : 0 < t) (m : ℕ) :
    HasSum (fun k : ℕ => law t (m+k)) ((1-Real.exp (-t))^m) := by
  have hq := ratio_bounds t ht
  have hs := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_left
    (Real.exp (-t)*(1-Real.exp (-t))^m)
  have hv : (Real.exp (-t)*(1-Real.exp (-t))^m)*
      (1-(1-Real.exp (-t)))⁻¹=(1-Real.exp (-t))^m := by
    have he := Real.exp_ne_zero (-t)
    field_simp
    ring
  rw [hv] at hs
  apply hs.congr_fun
  intro k
  rw [law,pow_add]
  ring

theorem full_target :
    (∀ t l : ℝ, 0 ≤ t → 0 ≤ l → (t=0 ∨ l < -Real.log (1-Real.exp (-t))) →
      HasSum (fun k : ℕ => Real.exp (l*(k+1))*law t k)
        (1+Real.exp (t-l)-Real.exp t)⁻¹) ∧
    (∃ C : ℝ, ∀ m : ℕ, ∃ s : ℝ, HasSum (fun k : ℕ => law 2 (m+k)) s ∧
      s ≤ C*Real.exp (-(-Real.log (1-Real.exp (-2))/2)*(m+1))) := by
  constructor
  · intro t l ht _ hl
    exact moment t l ht hl
  · let q : ℝ := 1-Real.exp (-2)
    have hq : 0 < q ∧ q < 1 := ratio_bounds 2 (by norm_num)
    refine ⟨Real.exp (-Real.log q/2), ?_⟩
    intro m
    refine ⟨q^m, tail_sum 2 (by norm_num) m, ?_⟩
    have hp : q^m=Real.exp ((m:ℝ)*Real.log q) := by
      rw [Real.exp_nat_mul,Real.exp_log hq.1]
    rw [hp]
    change Real.exp ((m:ℝ)*Real.log q) ≤
      Real.exp (-Real.log q/2)*Real.exp (-(-Real.log q/2)*((m:ℝ)+1))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_neg hq.1 hq.2
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hlog.le]

end OMA.Birth180608497


theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main :=
  OMA.Birth180608497.full_target
