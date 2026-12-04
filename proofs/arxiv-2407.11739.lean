import OMAStatements.S_arxiv_2407_11739
import Mathlib

namespace OMA.X_arxiv_2407_11739
open OMA.S_arxiv_2407_11739

noncomputable def e (d : ℕ) : Vec d := EuclideanSpace.single 0 1

lemma e_norm (d : ℕ) : ‖e d‖ = 1 := by simp [e]

lemma e_inner (d : ℕ) : inner ℝ (e d) (e d) = 1 := by
  rw [real_inner_self_eq_norm_sq, e_norm]; norm_num

noncomputable def seq (ψ : ℝ → ℝ) (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => seq ψ h k - h * ψ (seq ψ h k)

lemma reduce (d n : ℕ) (h : ℝ) (φ ψ : ℝ → ℝ) (hd : ∀ x, HasDerivAt φ (ψ x) x)
    (hmono : Monotone ψ) (hlip : LipschitzWith 1 ψ) (hmin : ∀ x, φ 0 ≤ φ x) (r : ℝ)
    (hr : r ≤ φ (seq ψ h n) - φ 0) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      r ≤ f (iterate f h x n) - f minimizer := by
  set E := e d with hE
  let f : Vec d → ℝ := fun y => φ (inner ℝ E y)
  have hgrad : ∀ y, HasGradientAt f (ψ (inner ℝ E y) • E) y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hd (inner ℝ E y)).comp_hasFDerivAt y ((innerSL ℝ E).hasFDerivAt (x := y))
    have key : InnerProductSpace.toDual ℝ (Vec d) (ψ (inner ℝ E y) • E) =
        ψ (inner ℝ E y) • innerSL ℝ E := by
      ext z
      show inner ℝ (ψ (inner ℝ E y) • E) z = ψ (inner ℝ E y) * inner ℝ E z
      rw [real_inner_smul_left]
    rw [key]; exact h1
  have hg : gradient f = fun y => ψ (inner ℝ E y) • E := funext fun y => (hgrad y).gradient
  refine ⟨f, E, 0, fun y => (hgrad y).hasFDerivAt.differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiff : Differentiable ℝ φ := fun x => (hd x).differentiableAt
    have hder : deriv φ = ψ := funext fun x => (hd x).deriv
    have hc : ConvexOn ℝ Set.univ φ := by
      apply Monotone.convexOn_univ_of_deriv hdiff
      rw [hder]; exact hmono
    have := hc.comp_linearMap ((innerSL ℝ E) : Vec d →ₗ[ℝ] ℝ)
    simpa [Function.comp_def, f] using this
  · rw [hg]
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, e_norm, mul_one, NNReal.coe_one, one_mul]
    have h2 := hlip.dist_le_mul (inner ℝ E y) (inner ℝ E z)
    rw [NNReal.coe_one, one_mul, Real.dist_eq (inner ℝ E y), ← inner_sub_right] at h2
    calc ‖ψ (inner ℝ E y) - ψ (inner ℝ E z)‖ = dist (ψ (inner ℝ E y)) (ψ (inner ℝ E z)) :=
          (dist_eq_norm _ _).symm
      _ ≤ |inner ℝ E (y - z)| := h2
      _ ≤ ‖E‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
      _ = dist y z := by rw [e_norm, one_mul, dist_eq_norm]
  · intro y; simp only [f, inner_zero_right]; exact hmin _
  · simp [E, e_norm]
  · have hit : ∀ k, iterate f h E k = seq ψ h k • E := by
      intro k
      induction k with
      | zero => simp [iterate, seq]
      | succ k ih =>
        simp only [iterate] at ih ⊢
        rw [Function.iterate_succ_apply', ih, hg]
        simp only [inner_smul_right, e_inner, mul_one, seq, smul_smul, ← sub_smul, E]
    rw [hit]
    simpa [f, inner_smul_right, e_inner, E, e_norm] using hr

lemma seq_id (h : ℝ) (k : ℕ) : seq id h k = (1 - h) ^ k := by
  induction k with
  | zero => simp [seq]
  | succ k ih => simp only [seq, id, ih]; ring

lemma quad (d n : ℕ) (h r : ℝ) (hr : r ≤ (1 - h) ^ (2 * n) / 2) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      r ≤ f (iterate f h x n) - f minimizer := by
  refine reduce d n h (fun x => x ^ 2 / 2) id (fun x => ?_) monotone_id LipschitzWith.id
    (fun x => by show (0:ℝ) ^ 2 / 2 ≤ x ^ 2 / 2; have := sq_nonneg x; linarith) r ?_
  · have := (hasDerivAt_pow 2 x).div_const 2
    have e : ((2:ℕ):ℝ) * x ^ (2 - 1) / 2 = id x := by simp
    rw [e] at this; exact this
  · rw [seq_id]; convert hr using 1; ring

noncomputable def clamp (δ : ℝ) (x : ℝ) : ℝ := max (-δ) (min δ x)

lemma clamp_cont (δ : ℝ) : Continuous (clamp δ) := by unfold clamp; fun_prop

noncomputable def huber (δ : ℝ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, clamp δ u

lemma huber_val (δ s : ℝ) (hδ : 0 < δ) (hs : δ ≤ s) : huber δ s = δ ^ 2 / 2 + δ * (s - δ) := by
  unfold huber
  have hi : ∀ a b : ℝ, IntervalIntegrable (clamp δ) MeasureTheory.volume a b :=
    fun a b => (clamp_cont δ).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ s)]
  have h1 : ∫ u in (0:ℝ)..δ, clamp δ u = ∫ u in (0:ℝ)..δ, u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hδ.le] at hu
    simp only [clamp]
    rw [min_eq_right hu.2, max_eq_right (by linarith [hu.1])]
  have h2 : ∫ u in δ..s, clamp δ u = ∫ u in δ..s, δ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    simp only [clamp]
    rw [min_eq_left hu.1, max_eq_right (by linarith)]
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma huber_case (d n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * h + 1)) ≤ f (iterate f h x n) - f minimizer := by
  set δ : ℝ := 1 / (2 * n * h + 1) with hδ
  have hpos : 0 < 2 * (n : ℝ) * h + 1 := by positivity
  have hδpos : 0 < δ := by positivity
  have hδmul : δ * (2 * n * h + 1) = 1 := by rw [hδ]; field_simp
  have hseq : ∀ k : ℕ, k ≤ n → seq (clamp δ) h k = 1 - k * h * δ := by
    intro k
    induction k with
    | zero => intro _; simp [seq]
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have e1 := ih (by omega)
      have hge : δ ≤ seq (clamp δ) h k := by
        rw [e1]; nlinarith [mul_nonneg hh hδpos.le]
      simp only [seq]
      rw [show clamp δ (seq (clamp δ) h k) = δ by
        simp only [clamp]; rw [min_eq_left hge, max_eq_right (by linarith)], e1]
      push_cast; ring
  have hsn := hseq n le_rfl
  have hge : δ ≤ seq (clamp δ) h n := by
    rw [hsn]; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hh) hδpos.le]
  refine reduce d n h (huber δ) (clamp δ)
    (fun x => ((clamp_cont δ).integral_hasStrictDerivAt 0 x).hasDerivAt) ?_ ?_ ?_ _ ?_
  · intro a b hab; exact max_le_max le_rfl (min_le_min le_rfl hab)
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    simp only [clamp]
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;>
      linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  · intro x
    have h0 : huber δ 0 = 0 := by simp [huber]
    rw [h0]
    rcases le_total 0 x with hx | hx
    · apply intervalIntegral.integral_nonneg hx
      intro u hu
      simp only [clamp]
      exact le_max_of_le_right (le_min hδpos.le hu.1)
    · unfold huber
      rw [intervalIntegral.integral_symm, neg_nonneg]
      have := intervalIntegral.integral_mono_on hx ((clamp_cont δ).intervalIntegrable x 0)
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (0:ℝ))) (fun u hu => by
          simp only [clamp]
          exact max_le (by linarith) (min_le_of_right_le hu.2))
      simpa using this
  · rw [huber_val δ _ hδpos hge, hsn]
    have h0 : huber δ 0 = 0 := by simp [huber]
    rw [h0]
    have : (1:ℝ) / (2 * (2 * n * h + 1)) = δ / 2 := by rw [hδ]; field_simp
    rw [this]
    nlinarith [hδmul]

end OMA.X_arxiv_2407_11739

open OMA.S_arxiv_2407_11739 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα heq
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 2 * (n : ℝ) * α + 1 := by positivity
  by_cases hc : 0 ≤ h ∧ h ≤ α
  · obtain ⟨f, x, m, h1, h2, h3, h4, h5, h6⟩ := OMA.X_arxiv_2407_11739.huber_case d n h hc.1
    refine ⟨f, x, m, h1, h2, h3, h4, h5, le_trans ?_ h6⟩
    apply one_div_le_one_div_of_le (by have := hc.1; positivity)
    nlinarith [mul_le_mul_of_nonneg_left hc.2 hn0]
  · apply OMA.X_arxiv_2407_11739.quad
    rcases lt_or_ge h 0 with hneg | hpos
    · have h1 : 1 ≤ (1 - h) ^ (2 * n) := one_le_pow₀ (by linarith)
      have h2 : 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num); nlinarith
      linarith
    · have hgt : α < h := by
        by_contra hh; exact hc ⟨hpos, not_lt.1 hh⟩
      rw [← heq, pow_mul, pow_mul]
      have : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
      have := pow_le_pow_left₀ (sq_nonneg _) this n
      linarith

