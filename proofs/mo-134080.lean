import OMAStatements.S_mo_134080
import Mathlib

namespace OMA.P_mo_134080

open OMA.S_mo_134080 Filter Topology

lemma sq2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)

lemma pdf_pos (b s x : ℝ) (hs : 0 < s) : 0 < pdf b s x := by
  unfold pdf; have := sq2pi_pos; positivity

lemma pdf_le (b s x : ℝ) (hs : 0 < s) : pdf b s x ≤ 1 / (s * Real.sqrt (2 * Real.pi)) := by
  unfold pdf
  have := sq2pi_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - b)]) (by positivity)

/-- exp (-y) ≤ 1 / y for y > 0 -/
lemma exp_neg_le (y : ℝ) (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le hy
  linarith [Real.add_one_le_exp y]

lemma pdf_eq_gauss (b s x : ℝ) (hs : 0 < s) :
    pdf b s x = ProbabilityTheory.gaussianPDFReal b (s ^ 2).toNNReal x := by
  rw [ProbabilityTheory.gaussianPDFReal_def, pdf]
  rw [Real.coe_toNNReal _ (by positivity)]
  have h : Real.sqrt (2 * Real.pi * s ^ 2) = s * Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, mul_comm]
  rw [h, div_eq_inv_mul]

lemma integral_pdf (b s : ℝ) (hs : 0 < s) : ∫ x, pdf b s x = 1 := by
  have : (fun x => pdf b s x) = ProbabilityTheory.gaussianPDFReal b (s ^ 2).toNNReal := by
    funext x; exact pdf_eq_gauss b s x hs
  rw [this, ProbabilityTheory.integral_gaussianPDFReal_eq_one]
  intro h
  rw [Real.toNNReal_eq_zero] at h
  nlinarith

lemma integrable_pdf (b s : ℝ) (hs : 0 < s) : MeasureTheory.Integrable (pdf b s) := by
  have : (fun x => pdf b s x) = ProbabilityTheory.gaussianPDFReal b (s ^ 2).toNNReal := by
    funext x; exact pdf_eq_gauss b s x hs
  rw [show pdf b s = fun x => pdf b s x from rfl, this]
  exact ProbabilityTheory.integrable_gaussianPDFReal _ _

lemma pdf_continuous (b s : ℝ) : Continuous (pdf b s) := by
  unfold pdf; fun_prop

variable {n : ℕ} (w μ σ : Fin n → ℝ)

lemma integral_mix (hσ : ∀ i, 0 < σ i) : ∫ x, mix w μ σ x = ∑ i, w i := by
  unfold mix
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_pdf _ _ (hσ i), mul_one]
  · intro i _; exact (integrable_pdf _ _ (hσ i)).const_mul _

lemma mix_continuous : Continuous (mix w μ σ) := by
  unfold mix
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (pdf_continuous _ _)

lemma exists_pos (h1 : ∑ i, w i = 1) (hσ : ∀ i, 0 < σ i) : ∃ x0, 0 < mix w μ σ x0 := by
  by_contra hc
  push Not at hc
  have h := integral_mix w μ σ hσ
  rw [h1] at h
  have : ∫ x, mix w μ σ x ≤ 0 := MeasureTheory.integral_nonpos hc
  linarith

lemma mix_bound (hσ : ∀ i, 0 < σ i) : ∃ K, 0 ≤ K ∧ ∀ x, mix w μ σ x ≤ K := by
  refine ⟨∑ i, |w i| * (1 / (σ i * Real.sqrt (2 * Real.pi))), ?_, fun x => ?_⟩
  · have := sq2pi_pos
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
      (le_of_lt (by have := hσ i; positivity))
  · unfold mix
    refine Finset.sum_le_sum fun i _ => ?_
    calc w i * pdf (μ i) (σ i) x ≤ |w i| * pdf (μ i) (σ i) x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt (pdf_pos _ _ _ (hσ i)))
      _ ≤ _ := mul_le_mul_of_nonneg_left (pdf_le _ _ _ (hσ i)) (abs_nonneg _)

lemma mix_small (hσ : ∀ i, 0 < σ i) (ε : ℝ) (hε : 0 < ε) :
    ∃ B, ∀ x, B ≤ x → mix w μ σ x ≤ ε := by
  have hp : ∀ b s : ℝ, 0 < s → Tendsto (pdf b s) atTop (𝓝 0) := by
    intro b s hs
    have h1 : Tendsto (fun x : ℝ => (x - b) ^ 2) atTop atTop := by
      have : Tendsto (fun x : ℝ => x + -b) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
      exact (tendsto_pow_atTop two_ne_zero).comp (by simpa [sub_eq_add_neg] using this)
    have h2 : Tendsto (fun x : ℝ => -((x - b) ^ 2) / (2 * s ^ 2)) atTop atBot := by
      have := h1.atTop_div_const (by positivity : (0:ℝ) < 2 * s ^ 2)
      exact (tendsto_neg_atTop_atBot.comp this).congr (fun x => by simp [neg_div])
    have := (Real.tendsto_exp_atBot.comp h2).div_const (s * Real.sqrt (2 * Real.pi))
    rw [zero_div] at this
    exact this
  have hm : Tendsto (mix w μ σ) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n))
      (fun i _ => (hp (μ i) (σ i) (hσ i)).const_mul (w i))
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hm).2 ε hε)
  exact ⟨B, fun x hx => le_of_lt (hB x hx)⟩

/-- printed heights: infimum zero -/
lemma printed_inf (hσ : ∀ i, 0 < σ i) (hnn : ∀ x, 0 ≤ mix w μ σ x) :
    sInf (printedHeights (mix w μ σ)) = 0 := by
  obtain ⟨K, hK0, hK⟩ := mix_bound w μ σ hσ
  have key : ∀ ε > 0, ε / 2 ∈ printedHeights (mix w μ σ) := by
    intro ε hε
    obtain ⟨B, hB⟩ := mix_small w μ σ hσ (ε / 2) (by linarith)
    set c := Real.sqrt (ε / (4 * (K + 1))) with hcdef
    have hc2 : c ^ 2 = ε / (4 * (K + 1)) := Real.sq_sqrt (by positivity)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    refine ⟨B + 1, c, hc, fun x => ?_⟩
    have he1 : 1 ≤ Real.exp ((x - (B + 1)) ^ 2 / (2 * c ^ 2)) := Real.one_le_exp (by positivity)
    by_cases hx : B ≤ x
    · calc mix w μ σ x ≤ ε / 2 := hB x hx
        _ ≤ ε / 2 * Real.exp ((x - (B + 1)) ^ 2 / (2 * c ^ 2)) :=
          le_mul_of_one_le_right (by linarith) he1
    · push Not at hx
      have hd : 1 ≤ (x - (B + 1)) ^ 2 := by nlinarith
      have hy : K + 1 ≤ ε / 2 * ((x - (B + 1)) ^ 2 / (2 * c ^ 2)) := by
        rw [hc2]
        have e : ε / 2 * ((x - (B + 1)) ^ 2 / (2 * (ε / (4 * (K + 1)))))
            = (x - (B + 1)) ^ 2 * (K + 1) := by
          field_simp
          ring
        rw [e]; nlinarith
      have hexp := Real.add_one_le_exp ((x - (B + 1)) ^ 2 / (2 * c ^ 2))
      calc mix w μ σ x ≤ K := hK x
        _ ≤ K + 1 := by linarith
        _ ≤ ε / 2 * ((x - (B + 1)) ^ 2 / (2 * c ^ 2)) := hy
        _ ≤ ε / 2 * Real.exp ((x - (B + 1)) ^ 2 / (2 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, key 1 one_pos⟩
  · rintro a ⟨b, c, hc, h⟩
    by_contra ha
    push Not at ha
    have h1 := h 0
    have h2 := hnn 0
    have h3 := Real.exp_pos ((0 - b) ^ 2 / (2 * c ^ 2))
    nlinarith
  · intro ε hε
    exact ⟨ε / 2, key ε hε, by linarith⟩

/-- a feasible proposal exists -/
lemma proposals_nonempty (hn : 0 < n) (hσ : ∀ i, 0 < σ i) :
    (proposals (mix w μ σ)).Nonempty := by
  set S := 2 * ∑ i, σ i with hSdef
  have hS : 0 < S := by
    have : 0 < ∑ i, σ i :=
      Finset.sum_pos (fun i _ => hσ i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    linarith
  have hσS : ∀ i, 2 * σ i ^ 2 ≤ S ^ 2 := by
    intro i
    have h1 : σ i ≤ ∑ j, σ j :=
      Finset.single_le_sum (fun j _ => (hσ j).le) (Finset.mem_univ i)
    have := hσ i
    nlinarith
  have hb : ∀ i x, pdf (μ i) (σ i) x ≤
      (S / σ i * Real.exp (μ i ^ 2 / (2 * σ i ^ 2))) * pdf 0 S x := by
    intro i x
    have hs := hσ i
    have hpi := sq2pi_pos
    have e : (S / σ i * Real.exp (μ i ^ 2 / (2 * σ i ^ 2))) * pdf 0 S x
        = Real.exp (μ i ^ 2 / (2 * σ i ^ 2) + -((x - 0) ^ 2) / (2 * S ^ 2))
          / (σ i * Real.sqrt (2 * Real.pi)) := by
      unfold pdf
      rw [Real.exp_add]
      field_simp
    rw [e]
    unfold pdf
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h1 : -(x - μ i) ^ 2 ≤ μ i ^ 2 - x ^ 2 / 2 := by nlinarith [sq_nonneg (x / 2 - μ i)]
    have h2 : x ^ 2 / (2 * S ^ 2) ≤ x ^ 2 / (4 * σ i ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith [hσS i])
    calc -((x - μ i) ^ 2) / (2 * σ i ^ 2) ≤ (μ i ^ 2 - x ^ 2 / 2) / (2 * σ i ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = μ i ^ 2 / (2 * σ i ^ 2) - x ^ 2 / (4 * σ i ^ 2) := by field_simp; ring
      _ ≤ μ i ^ 2 / (2 * σ i ^ 2) - x ^ 2 / (2 * S ^ 2) := by linarith
      _ = μ i ^ 2 / (2 * σ i ^ 2) + -((x - 0) ^ 2) / (2 * S ^ 2) := by ring
  refine ⟨(∑ i, |w i| * (S / σ i * Real.exp (μ i ^ 2 / (2 * σ i ^ 2))), 0, S), hS, fun x => ?_⟩
  simp only
  unfold mix
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc w i * pdf (μ i) (σ i) x ≤ |w i| * pdf (μ i) (σ i) x :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt (pdf_pos _ _ _ (hσ i)))
    _ ≤ |w i| * ((S / σ i * Real.exp (μ i ^ 2 / (2 * σ i ^ 2))) * pdf 0 S x) :=
        mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)
    _ = _ := by ring

/-- geometric mean of two proposals -/
lemma geo_sq (M M' b b' s s' x : ℝ) (hs : 0 < s) (hs' : 0 < s') (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    (Real.sqrt (M * M') * Real.sqrt (2 * s * s' / (s ^ 2 + s' ^ 2)) *
        Real.exp (-(b - b') ^ 2 / (4 * (s ^ 2 + s' ^ 2))) *
        pdf ((b * s' ^ 2 + b' * s ^ 2) / (s ^ 2 + s' ^ 2))
          (Real.sqrt (2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2))) x) ^ 2
      = (M * pdf b s x) * (M' * pdf b' s' x) := by
  have hD : 0 < s ^ 2 + s' ^ 2 := by positivity
  have hsb2 : Real.sqrt (2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2)) ^ 2
      = 2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(b - b') ^ 2 / (4 * (s ^ 2 + s' ^ 2))) ^ 2 *
      Real.exp (-((x - (b * s' ^ 2 + b' * s ^ 2) / (s ^ 2 + s' ^ 2)) ^ 2) /
        (2 * Real.sqrt (2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2)) ^ 2)) ^ 2
      = Real.exp (-((x - b) ^ 2) / (2 * s ^ 2)) * Real.exp (-((x - b') ^ 2) / (2 * s' ^ 2)) := by
    rw [hsb2]
    simp only [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold pdf
  have h2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpi := sq2pi_pos
  have hu : Real.sqrt (M * M') ^ 2 = M * M' := Real.sq_sqrt (mul_nonneg hM hM')
  have hv : Real.sqrt (2 * s * s' / (s ^ 2 + s' ^ 2)) ^ 2 = 2 * s * s' / (s ^ 2 + s' ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hsbpos : 0 < Real.sqrt (2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  generalize Real.sqrt (M * M') = u at hu ⊢
  generalize Real.sqrt (2 * s * s' / (s ^ 2 + s' ^ 2)) = v at hv ⊢
  generalize Real.sqrt (2 * s ^ 2 * s' ^ 2 / (s ^ 2 + s' ^ 2)) = sb at hsb2 hexp hsbpos ⊢
  generalize Real.sqrt (2 * Real.pi) = r at h2pi hpi ⊢
  generalize Real.exp (-(b - b') ^ 2 / (4 * (s ^ 2 + s' ^ 2))) = A at hexp ⊢
  generalize Real.exp (-((x - (b * s' ^ 2 + b' * s ^ 2) / (s ^ 2 + s' ^ 2)) ^ 2) /
    (2 * sb ^ 2)) = B at hexp ⊢
  calc (u * v * A * (B / (sb * r))) ^ 2 = u ^ 2 * v ^ 2 * (A ^ 2 * B ^ 2) / (sb ^ 2 * r ^ 2) := by
        field_simp
    _ = _ := by
        rw [hu, hv, hexp, hsb2, h2pi]
        field_simp
        rw [h2pi]
        ring

lemma geo_mean (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (x0 : ℝ) (hx0 : 0 < f x0) (p q : ℝ × ℝ × ℝ)
    (hp : p ∈ proposals f) (hq : q ∈ proposals f) (hne : p ≠ q) :
    ∃ r ∈ proposals f, r.1 < max p.1 q.1 := by
  obtain ⟨M, b, s⟩ := p
  obtain ⟨M', b', s'⟩ := q
  obtain ⟨hs, hp⟩ := hp
  obtain ⟨hs', hq⟩ := hq
  simp only at hs hs' hp hq ⊢
  have hMpos : 0 < M := by
    have h1 := hp x0; have h2 := pdf_pos b s x0 hs
    by_contra h; push Not at h; nlinarith
  have hMpos' : 0 < M' := by
    have h1 := hq x0; have h2 := pdf_pos b' s' x0 hs'
    by_contra h; push Not at h; nlinarith
  by_cases hbs : b = b' ∧ s = s'
  · obtain ⟨rfl, rfl⟩ := hbs
    have hMM : M ≠ M' := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hMM with h | h
    · exact ⟨(M, b, s), ⟨hs, hp⟩, lt_of_lt_of_le h (le_max_right _ _)⟩
    · exact ⟨(M', b, s), ⟨hs', hq⟩, lt_of_lt_of_le h (le_max_left _ _)⟩
  · set D := s ^ 2 + s' ^ 2 with hD
    have hD0 : 0 < D := by positivity
    set Mb := Real.sqrt (M * M') * Real.sqrt (2 * s * s' / D) *
        Real.exp (-(b - b') ^ 2 / (4 * D)) with hMb
    refine ⟨(Mb, (b * s' ^ 2 + b' * s ^ 2) / D, Real.sqrt (2 * s ^ 2 * s' ^ 2 / D)),
      ⟨Real.sqrt_pos.mpr (by positivity), fun x => ?_⟩, ?_⟩
    · simp only
      have hsq := geo_sq M M' b b' s s' x hs hs' hMpos.le hMpos'.le
      have hnn : 0 ≤ Mb * pdf ((b * s' ^ 2 + b' * s ^ 2) / D)
          (Real.sqrt (2 * s ^ 2 * s' ^ 2 / D)) x := by
        have := pdf_pos ((b * s' ^ 2 + b' * s ^ 2) / D) (Real.sqrt (2 * s ^ 2 * s' ^ 2 / D)) x
          (Real.sqrt_pos.mpr (by positivity))
        positivity
      rw [← pow_le_pow_iff_left₀ (hf x) hnn two_ne_zero, hsq]
      rw [sq]
      exact mul_le_mul (hp x) (hq x) (hf x) (by have := pdf_pos b s x hs; positivity)
    · simp only
      have hsqrt : Real.sqrt (M * M') ≤ max M M' := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [le_max_left M M', le_max_right M M']
      have hA : Real.sqrt (2 * s * s' / D) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one hD0]; nlinarith [sq_nonneg (s - s')]
      have hE : Real.exp (-(b - b') ^ 2 / (4 * D)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (b - b')]) (by positivity)
      have hstrict : Real.sqrt (2 * s * s' / D) * Real.exp (-(b - b') ^ 2 / (4 * D)) < 1 := by
        rcases not_and_or.mp hbs with h | h
        · have hE' : Real.exp (-(b - b') ^ 2 / (4 * D)) < 1 := by
            rw [Real.exp_lt_one_iff]
            apply div_neg_of_neg_of_pos _ (by positivity)
            have : 0 < (b - b') ^ 2 := by
              have : b - b' ≠ 0 := sub_ne_zero.mpr h
              positivity
            linarith
          calc Real.sqrt (2 * s * s' / D) * Real.exp (-(b - b') ^ 2 / (4 * D))
              ≤ 1 * Real.exp (-(b - b') ^ 2 / (4 * D)) :=
                mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
            _ < 1 := by linarith
        · have hA' : Real.sqrt (2 * s * s' / D) < 1 := by
            rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hD0]
            have : 0 < (s - s') ^ 2 := by
              have : s - s' ≠ 0 := sub_ne_zero.mpr h
              positivity
            nlinarith
          calc Real.sqrt (2 * s * s' / D) * Real.exp (-(b - b') ^ 2 / (4 * D))
              ≤ Real.sqrt (2 * s * s' / D) * 1 :=
                mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)
            _ < 1 := by linarith
      have hsq0 : 0 < Real.sqrt (M * M') := Real.sqrt_pos.mpr (by positivity)
      calc Mb = Real.sqrt (M * M') * (Real.sqrt (2 * s * s' / D) *
            Real.exp (-(b - b') ^ 2 / (4 * D))) := by rw [hMb]; ring
        _ < Real.sqrt (M * M') * 1 := mul_lt_mul_of_pos_left hstrict hsq0
        _ ≤ max M M' := by linarith

lemma pdf_mul_sq_le (b s y : ℝ) (hs : 0 < s) :
    pdf b s y * (y - b) ^ 2 ≤ 2 * s / Real.sqrt (2 * Real.pi) := by
  have hpi := sq2pi_pos
  by_cases hy : y = b
  · subst hy; simp; positivity
  · have hd : 0 < (y - b) ^ 2 := by
      have : y - b ≠ 0 := sub_ne_zero.mpr hy
      positivity
    have he := exp_neg_le ((y - b) ^ 2 / (2 * s ^ 2)) (by positivity)
    unfold pdf
    rw [neg_div] 
    calc Real.exp (-((y - b) ^ 2 / (2 * s ^ 2))) / (s * Real.sqrt (2 * Real.pi)) * (y - b) ^ 2
        ≤ 1 / ((y - b) ^ 2 / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi)) * (y - b) ^ 2 := by
          gcongr
      _ = 2 * s / Real.sqrt (2 * Real.pi) := by field_simp

/-- a minimizing proposal exists -/
lemma exists_min (h1 : ∑ i, w i = 1) (hn : 0 < n) (hσ : ∀ i, 0 < σ i)
    (hnn : ∀ x, 0 ≤ mix w μ σ x) :
    ∃ p ∈ proposals (mix w μ σ), ∀ q ∈ proposals (mix w μ σ), p.1 ≤ q.1 := by
  set f := mix w μ σ with hfdef
  have hpi := sq2pi_pos
  obtain ⟨x0, hx0⟩ := exists_pos w μ σ h1 hσ
  have hfc : Continuous f := mix_continuous w μ σ
  obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hfc x0 (f x0 / 2) (by linarith)
  set x1 := x0 + r / 2 with hx1
  set δ := f x0 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hfx0 : δ ≤ f x0 := by linarith
  have hfx1 : δ ≤ f x1 := by
    have := hball x1 (by rw [Real.dist_eq, hx1]; rw [abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).1
    linarith
  -- positivity of heights
  have hMpos : ∀ q ∈ proposals f, 0 < q.1 := by
    intro q hq
    have h1 := hq.2 x0; have h2 := pdf_pos q.2.1 q.2.2 x0 hq.1
    by_contra h; push Not at h; nlinarith
  set m := sInf (Prod.fst '' proposals f) with hm
  have hne : (Prod.fst '' proposals f).Nonempty :=
    (proposals_nonempty w μ σ hn hσ).image _
  have hbdd : BddBelow (Prod.fst '' proposals f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (hMpos q hq).le
  have hm_le : ∀ q ∈ proposals f, m ≤ q.1 := fun q hq => csInf_le hbdd ⟨q, hq, rfl⟩
  have hm0 : 0 ≤ m := le_csInf hne (by rintro _ ⟨q, hq, rfl⟩; exact (hMpos q hq).le)
  have hseq : ∀ k : ℕ, ∃ q ∈ proposals f, q.1 < m + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt0 : m < m + 1 / ((k : ℝ) + 1) := by linarith
    obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hlt0
    exact ⟨q, hq, hlt⟩
  choose P hP hPlt using hseq
  set K := m + 1 with hK
  have hK0 : 0 < K := by linarith
  have hPK : ∀ k, (P k).1 ≤ K := by
    intro k
    have := hPlt k
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    linarith
  -- bounds
  have hlow : ∀ k y, δ ≤ f y → δ * (y - (P k).2.1) ^ 2 ≤ 2 * K * (P k).2.2 / Real.sqrt (2 * Real.pi) := by
    intro k y hy
    have h1 := (hP k).2 y
    have h2 := pdf_mul_sq_le (P k).2.1 (P k).2.2 y (hP k).1
    have h3 := hMpos _ (hP k)
    have h4 := pdf_pos (P k).2.1 (P k).2.2 y (hP k).1
    have h5 : δ * (y - (P k).2.1) ^ 2 ≤ (P k).1 * pdf (P k).2.1 (P k).2.2 y * (y - (P k).2.1) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans hy h1) (sq_nonneg _)
    have h6 : (P k).1 * pdf (P k).2.1 (P k).2.2 y * (y - (P k).2.1) ^ 2 ≤
        K * (2 * (P k).2.2 / Real.sqrt (2 * Real.pi)) := by
      rw [mul_assoc]
      exact mul_le_mul (hPK k) h2 (by positivity) hK0.le
    calc δ * (y - (P k).2.1) ^ 2 ≤ K * (2 * (P k).2.2 / Real.sqrt (2 * Real.pi)) := h5.trans h6
      _ = 2 * K * (P k).2.2 / Real.sqrt (2 * Real.pi) := by ring
  set shi := K / (δ * Real.sqrt (2 * Real.pi)) with hshi
  have hshi_b : ∀ k, (P k).2.2 ≤ shi := by
    intro k
    have hs := (hP k).1
    have h1 := (hP k).2 x0
    have h2 := pdf_le (P k).2.1 (P k).2.2 x0 hs
    have h3 : δ ≤ K * (1 / ((P k).2.2 * Real.sqrt (2 * Real.pi))) :=
      le_trans hfx0 (le_trans h1 (mul_le_mul (hPK k) h2 (le_of_lt (pdf_pos _ _ _ hs)) hK0.le))
    rw [hshi, le_div_iff₀ (by positivity)]
    rw [mul_one_div, le_div_iff₀ (by positivity)] at h3
    nlinarith
  set slo := δ * (r ^ 2 / 16) * Real.sqrt (2 * Real.pi) / (2 * K) with hslo
  have hslo0 : 0 < slo := by positivity
  have hslo_b : ∀ k, slo ≤ (P k).2.2 := by
    intro k
    have key : r ^ 2 / 16 ≤ (x0 - (P k).2.1) ^ 2 ∨ r ^ 2 / 16 ≤ (x1 - (P k).2.1) ^ 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨ha, hb⟩ := hc
      have e : r ^ 2 / 16 = (r / 4) ^ 2 := by ring
      rw [e] at ha hb
      have ha2 := abs_lt.mp (abs_lt_of_sq_lt_sq ha (by positivity))
      have hb2 := abs_lt.mp (abs_lt_of_sq_lt_sq hb (by positivity))
      rw [hx1] at hb2
      linarith [ha2.1, ha2.2, hb2.1, hb2.2]
    have hfin : δ * (r ^ 2 / 16) ≤ 2 * K * (P k).2.2 / Real.sqrt (2 * Real.pi) := by
      rcases key with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left h hδ0.le) (hlow k x0 hfx0)
      · exact le_trans (mul_le_mul_of_nonneg_left h hδ0.le) (hlow k x1 hfx1)
    rw [hslo, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ hpi] at hfin
    linarith
  set R2 := 2 * K * shi / Real.sqrt (2 * Real.pi) / δ with hR2
  have hb_b : ∀ k, (x0 - (P k).2.1) ^ 2 ≤ R2 := by
    intro k
    have h1 := hlow k x0 hfx0
    have h2 : 2 * K * (P k).2.2 / Real.sqrt (2 * Real.pi) ≤ 2 * K * shi / Real.sqrt (2 * Real.pi) := by
      gcongr; exact hshi_b k
    rw [hR2, le_div_iff₀ hδ0]
    linarith
  set Kset := Set.Icc (x0 - Real.sqrt R2) (x0 + Real.sqrt R2) ×ˢ Set.Icc slo shi with hKset
  have hcpt : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ k, ((P k).2.1, (P k).2.2) ∈ Kset := by
    intro k
    refine ⟨?_, hslo_b k, hshi_b k⟩
    have := Real.abs_le_sqrt (hb_b k)
    rw [abs_le] at this
    constructor <;> linarith [this.1, this.2]
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hmem
  have hzs : 0 < z.2 := lt_of_lt_of_le hslo0 hz.2.1
  have hbl : Tendsto (fun k => (P (φ k)).2.1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hlim
  have hsl : Tendsto (fun k => (P (φ k)).2.2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hlim
  have hMl : Tendsto (fun k => (P k).1) atTop (𝓝 m) := by
    have hup : Tendsto (fun k : ℕ => m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => hm_le _ (hP k)) (fun k => (hPlt k).le)
  have hMl' := hMl.comp hφ.tendsto_atTop
  refine ⟨(m, z.1, z.2), ⟨hzs, fun x => ?_⟩, fun q hq => hm_le q hq⟩
  simp only
  have hcont : Tendsto (fun k => (P (φ k)).1 * pdf (P (φ k)).2.1 (P (φ k)).2.2 x) atTop
      (𝓝 (m * pdf z.1 z.2 x)) := by
    unfold pdf
    refine hMl'.mul (Tendsto.div ?_ ?_ ?_)
    · refine (Real.continuous_exp.tendsto _).comp (Tendsto.div ?_ ?_ ?_)
      · exact ((tendsto_const_nhds.sub hbl).pow 2).neg
      · exact tendsto_const_nhds.mul (hsl.pow 2)
      · positivity
    · exact hsl.mul tendsto_const_nhds
    · positivity
  exact ge_of_tendsto' hcont (fun k => (hP (φ k)).2 x)

end OMA.P_mo_134080

open OMA.P_mo_134080 in
theorem OMA.solution : type_of% @OMA.S_mo_134080.main := by
  intro n hn w μ σ h1 hσ hnn
  refine ⟨printed_inf w μ σ hσ hnn, ?_, ?_⟩
  · rintro ⟨b, c, _, hc⟩
    obtain ⟨x0, hx0⟩ := exists_pos w μ σ h1 hσ
    have := hc x0
    rw [zero_mul] at this
    linarith
  · obtain ⟨p, hp, hpmin⟩ := exists_min w μ σ h1 hn hσ hnn
    refine ⟨p, ⟨hp, hpmin⟩, fun q ⟨hq, hqmin⟩ => ?_⟩
    by_contra hne
    obtain ⟨x0, hx0⟩ := exists_pos w μ σ h1 hσ
    obtain ⟨r, hr, hrlt⟩ := geo_mean _ hnn x0 hx0 q p hq hp hne
    have h1 := hpmin q hq
    have h2 := hqmin p hp
    have h3 := hpmin r hr
    have : max q.1 p.1 = p.1 := max_eq_right h2
    linarith
