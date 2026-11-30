import OMAStatements.S_arxiv_2101_12274
import Mathlib

-- Lemmas 3.3 and 3.2 (eigenvalue form) of arXiv:2101.12274.
-- Lemma 3.3: |e^w - e^z|^2 = (e^u - e^x)^2 + 4 e^(u+x) sin^2((v-y)/2), then a lower bound
-- sin t >= t sin(eps/2)/pi on [0, pi - eps/2].
-- Lemma 3.2: induction on the family, using |1 + a - e^a| <= |a|^2 e^|a| / 2.

namespace OMA.Proof_arxiv_2101_12274

open Finset

theorem sin_lower (ε t : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi) (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi - ε / 2) : t * Real.sin (ε / 2) / Real.pi ≤ Real.sin t := by
  have hpi := Real.pi_pos
  have hs1 : Real.sin (ε / 2) ≤ 1 := Real.sin_le_one _
  have hs0 : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_iff₀ hpi]
  rcases le_total t (Real.pi / 2) with h | h
  · have h1 : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht0 h
    have h2 : 2 / Real.pi * t * Real.pi = 2 * t := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h1 hpi.le]
  · have h1 : Real.sin (ε / 2) ≤ Real.sin (Real.pi - t) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h1
    have h3 : 0 ≤ Real.sin t := le_trans hs0.le h1
    nlinarith

theorem lemma33 (C ε : ℝ) (_hC : 0 < C) (hε : 0 < ε) (hεπ : ε < Real.pi) (z : ℂ)
    (hz : z ∈ OMA.S_arxiv_2101_12274.region C ε) (w : ℂ)
    (hw : w ∈ OMA.S_arxiv_2101_12274.region C ε) :
    |(z - w).im| ≤
      Real.pi * Real.exp C / Real.sin (ε / 2) * ‖Complex.exp w - Complex.exp z‖ := by
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hpi := Real.pi_pos
  have hs0 : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hN0 : 0 ≤ ‖Complex.exp w - Complex.exp z‖ := norm_nonneg _
  have hθ' : (z - w).im = z.im - w.im := by simp
  rw [hθ']
  have habs : |z.im - w.im| ≤ 2 * Real.pi - ε := by rw [abs_le]; constructor <;> linarith
  have hm0 : 0 < Real.exp (-C) := Real.exp_pos _
  have ha : Real.exp (-C) ≤ Real.exp w.re :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw1).1])
  have hb : Real.exp (-C) ≤ Real.exp z.re :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz1).1])
  have hSlow : |z.im - w.im| / 2 * Real.sin (ε / 2) / Real.pi ≤ Real.sin (|z.im - w.im| / 2) :=
    sin_lower ε (|z.im - w.im| / 2) hε hεπ (by positivity) (by linarith)
  have hS0 : 0 ≤ Real.sin (|z.im - w.im| / 2) := le_trans (by positivity) hSlow
  have hsq : ‖Complex.exp w - Complex.exp z‖ ^ 2 = (Real.exp w.re - Real.exp z.re) ^ 2 +
      4 * (Real.exp w.re * Real.exp z.re) * Real.sin (|z.im - w.im| / 2) ^ 2 := by
    have hS2 : Real.sin (|z.im - w.im| / 2) ^ 2 = (1 - Real.cos (z.im - w.im)) / 2 := by
      have h1 : Real.cos |z.im - w.im| = 1 - 2 * Real.sin (|z.im - w.im| / 2) ^ 2 := by
        have h0 := Real.cos_two_mul (|z.im - w.im| / 2)
        rw [show 2 * (|z.im - w.im| / 2) = |z.im - w.im| by ring] at h0
        have h2 := Real.sin_sq_add_cos_sq (|z.im - w.im| / 2)
        rw [h0]; nlinarith
      rw [Real.cos_abs] at h1
      linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im]
    rw [hS2, Real.cos_sub]
    have e1 := Real.sin_sq_add_cos_sq z.im
    have e2 := Real.sin_sq_add_cos_sq w.im
    linear_combination (Real.exp z.re ^ 2) * e1 + (Real.exp w.re ^ 2) * e2
  have hge : (2 * Real.exp (-C) * Real.sin (|z.im - w.im| / 2)) ^ 2 ≤
      ‖Complex.exp w - Complex.exp z‖ ^ 2 := by
    rw [hsq]
    have h1 : Real.exp (-C) * Real.exp (-C) ≤ Real.exp w.re * Real.exp z.re :=
      mul_le_mul ha hb hm0.le (le_trans hm0.le ha)
    nlinarith [sq_nonneg (Real.exp w.re - Real.exp z.re),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin (|z.im - w.im| / 2)))]
  have hge' : 2 * Real.exp (-C) * Real.sin (|z.im - w.im| / 2) ≤
      ‖Complex.exp w - Complex.exp z‖ := le_of_pow_le_pow_left₀ two_ne_zero hN0 hge
  have hmC : Real.exp C * Real.exp (-C) = 1 := by rw [← Real.exp_add]; simp
  have key : |z.im - w.im| * Real.sin (ε / 2) ≤
      Real.pi * Real.exp C * ‖Complex.exp w - Complex.exp z‖ := by
    have h1 : |z.im - w.im| / 2 * Real.sin (ε / 2) ≤ Real.sin (|z.im - w.im| / 2) * Real.pi :=
      (div_le_iff₀ hpi).mp hSlow
    have h2 : Real.exp C * (2 * Real.exp (-C) * Real.sin (|z.im - w.im| / 2)) ≤
        Real.exp C * ‖Complex.exp w - Complex.exp z‖ :=
      mul_le_mul_of_nonneg_left hge' (Real.exp_pos _).le
    have h3 : Real.exp C * (2 * Real.exp (-C) * Real.sin (|z.im - w.im| / 2)) =
        2 * Real.sin (|z.im - w.im| / 2) := by
      rw [show Real.exp C * (2 * Real.exp (-C) * Real.sin (|z.im - w.im| / 2)) =
        (Real.exp C * Real.exp (-C)) * (2 * Real.sin (|z.im - w.im| / 2)) by ring, hmC, one_mul]
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  exact key

theorem real_exp_bound (t : ℝ) (ht : 0 ≤ t) :
    Real.exp t - 1 - t ≤ 1 / 2 * t ^ 2 * Real.exp t := by
  have hmono : MonotoneOn (fun x : ℝ => 1 / 2 * x ^ 2 * Real.exp x - Real.exp x + 1 + x)
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hd : HasDerivAt (fun x : ℝ => 1 / 2 * x ^ 2 * Real.exp x - Real.exp x + 1 + x)
          ((1 / 2 * (2 * x ^ 1 * 1)) * Real.exp x + 1 / 2 * x ^ 2 * Real.exp x - Real.exp x + 0 + 1)
          x := by
        have h1 := ((((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_exp x))
        exact (((h1.sub (Real.hasDerivAt_exp x)).add (hasDerivAt_const x (1 : ℝ))).add
          (hasDerivAt_id x))
      rw [hd.deriv]
      have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
      nlinarith [Real.exp_pos x, sq_nonneg x]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp at h
  linarith

theorem cexp_bound (a : ℂ) : ‖1 + a - Complex.exp a‖ ≤ 1 / 2 * ‖a‖ ^ 2 * Real.exp ‖a‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum a 2
  simp [Finset.sum_range_succ] at h
  have h2 := real_exp_bound ‖a‖ (norm_nonneg a)
  rw [← norm_neg, show -(1 + a - Complex.exp a) = Complex.exp a - (1 + a) by ring]
  linarith

theorem lemma32 (n : ℕ) (l : Fin n → ℂ) :
    ‖∏ i, (1 + l i) - Complex.exp (∑ i, l i)‖ ≤
      1 / 2 * (∑ i, ‖l i‖ ^ 2) * Real.exp (∑ i, ‖l i‖) := by
  have gen : ∀ s : Finset (Fin n), ‖∏ i ∈ s, (1 + l i) - Complex.exp (∑ i ∈ s, l i)‖ ≤
      1 / 2 * (∑ i ∈ s, ‖l i‖ ^ 2) * Real.exp (∑ i ∈ s, ‖l i‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
        Complex.exp_add, Real.exp_add]
      have hE : ‖Complex.exp (∑ i ∈ s, l i)‖ ≤ Real.exp (∑ i ∈ s, ‖l i‖) := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr
          (le_trans (Complex.re_le_norm _) (norm_sum_le _ _))
      have hS2 : 0 ≤ ∑ i ∈ s, ‖l i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
      have h1 : ‖1 + l j‖ ≤ Real.exp ‖l j‖ := by
        calc ‖1 + l j‖ ≤ ‖(1 : ℂ)‖ + ‖l j‖ := norm_add_le _ _
          _ = ‖l j‖ + 1 := by rw [norm_one]; ring
          _ ≤ Real.exp ‖l j‖ := Real.add_one_le_exp _
      have h2 := cexp_bound (l j)
      have hsplit : (1 + l j) * ∏ i ∈ s, (1 + l i) -
          Complex.exp (l j) * Complex.exp (∑ i ∈ s, l i) =
          (1 + l j) * (∏ i ∈ s, (1 + l i) - Complex.exp (∑ i ∈ s, l i)) +
            (1 + l j - Complex.exp (l j)) * Complex.exp (∑ i ∈ s, l i) := by
        ring
      rw [hsplit]
      calc ‖(1 + l j) * (∏ i ∈ s, (1 + l i) - Complex.exp (∑ i ∈ s, l i)) +
            (1 + l j - Complex.exp (l j)) * Complex.exp (∑ i ∈ s, l i)‖
          ≤ ‖1 + l j‖ * ‖∏ i ∈ s, (1 + l i) - Complex.exp (∑ i ∈ s, l i)‖ +
            ‖1 + l j - Complex.exp (l j)‖ * ‖Complex.exp (∑ i ∈ s, l i)‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul]
        _ ≤ Real.exp ‖l j‖ * (1 / 2 * (∑ i ∈ s, ‖l i‖ ^ 2) * Real.exp (∑ i ∈ s, ‖l i‖)) +
            (1 / 2 * ‖l j‖ ^ 2 * Real.exp ‖l j‖) * Real.exp (∑ i ∈ s, ‖l i‖) := by
            gcongr
        _ = 1 / 2 * (‖l j‖ ^ 2 + ∑ i ∈ s, ‖l i‖ ^ 2) *
            (Real.exp ‖l j‖ * Real.exp (∑ i ∈ s, ‖l i‖)) := by ring
  exact gen Finset.univ

end OMA.Proof_arxiv_2101_12274

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12274.main :=
  ⟨OMA.Proof_arxiv_2101_12274.lemma33, OMA.Proof_arxiv_2101_12274.lemma32⟩
