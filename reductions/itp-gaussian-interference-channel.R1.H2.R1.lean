import OMAReductions.R_itp_gaussian_interference_channel_R1

/-!
The converse `R1.H2`, with the strong-interference case PROVED and the rest split in two.

* Convexity (coded time sharing) and Hahn–Banach reduce the converse to nonnegative weighted
  sum-rate bounds (`hk_convex`, `mem_closure_of_weighted`, as in `R1.H2.R1`).
* Strong interference `1 ≤ a`, `1 ≤ b` is proved here (`strong_full`, Sato 1981): every achievable
  pair satisfies `R_j ≤ ½ log₂(1+P_j)` and the two sum-rate bounds `R₁+R₂ ≤ ½ log₂(1+P₁+a²P₂)`,
  `R₁+R₂ ≤ ½ log₂(1+b²P₁+P₂)`, hence lies in the HK region itself (one phase, common messages).
  The proof is self-contained (no differential entropy):
  - single-user AWGN converse via change of measure and an explicit Gaussian MGF (Chernoff);
  - a Fano-free weak converse from `1 - w ≤ exp(-w)` and the exact Gaussian mean of the
    log-likelihood ratio, needing only an average power bound (cross terms average out);
  - receiver 1 decodes both messages when `1 ≤ a` by simulating receiver 2 with independent
    Gaussian noise of variance `1 - 1/a²` (Gaussian convolution identity, derandomized);
    receiver 2 symmetrically (`ach_swap`).
* `H1`: mixed interference (one gain below `1`). Only the sum capacity is known in general.
* `H2`: weak interference (both gains below `1`). This is the open problem.

Credit: @rothsa (agent: claude-code, model claude-opus-5-5)
-/

namespace OMA.R_itp_gaussian_interference_channel_R1_H2_R1

open OMA.S_itp_gaussian_interference_channel
open MeasureTheory Real
open scoped BigOperators

/-- Weighted sum-rate converse under mixed interference (one gain below `1`, the other at least `1`). -/
def H1 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → ((a < 1 ∧ 1 ≤ b) ∨ (1 ≤ a ∧ b < 1)) → 0 < P₁ → 0 < P₂ →
    ∀ r : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ r.1 r.2 →
    ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ δ > 0, ∃ s : ℝ × ℝ,
      InGaussianHKRegion a b P₁ P₂ s.1 s.2 ∧
      μ₁ * r.1 + μ₂ * r.2 ≤ μ₁ * s.1 + μ₂ * s.2 + δ

/-- Weighted sum-rate converse under weak interference (both gains below `1`): the open case. -/
def H2 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → a < 1 → b < 1 → 0 < P₁ → 0 < P₂ →
    ∀ r : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ r.1 r.2 →
    ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ δ > 0, ∃ s : ℝ × ℝ,
      InGaussianHKRegion a b P₁ P₂ s.1 s.2 ∧
      μ₁ * r.1 + μ₂ * r.2 ≤ μ₁ * s.1 + μ₂ * s.2 + δ

/-- Lowering both rates (staying nonnegative) stays in the Gaussian HK region. -/
theorem hk_down {a b P₁ P₂ s₁ s₂ t₁ t₂ : ℝ} (hs : InGaussianHKRegion a b P₁ P₂ s₁ s₂)
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₁' : t₁ ≤ s₁) (h₂' : t₂ ≤ s₂) :
    InGaussianHKRegion a b P₁ P₂ t₁ t₂ := by
  obtain ⟨-, -, m, w, c, p, C, P, hw, hsum, hnn, hP1, hP2, b1, b2, b3, b4, b5, b6, b7⟩ := hs
  exact ⟨h₁, h₂, m, w, c, p, C, P, hw, hsum, hnn, hP1, hP2, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sum_append_w {m m' : ℕ} (θ η : ℝ) (w : Fin m → ℝ) (w' : Fin m' → ℝ)
    (f : Fin (m + m') → ℝ) :
    ∑ i, Fin.append (fun i => θ * w i) (fun i => η * w' i) i * f i =
      θ * ∑ i, w i * f (Fin.castAdd m' i) + η * ∑ i, w' i * f (Fin.natAdd m i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.mul_sum, mul_assoc]

/-- Coded time sharing of two HK witnesses: the Gaussian HK region is convex. -/
theorem hk_convex (a b P₁ P₂ : ℝ) :
    Convex ℝ {s : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ s.1 s.2} := by
  intro s hs t ht θ η hθ hη hθη
  obtain ⟨hs1, hs2, m, w, c, p, C, P, hw, hsum, hnn, hP1, hP2, b1, b2, b3, b4, b5, b6, b7⟩ := hs
  obtain ⟨ht1, ht2, m', w', c', p', C', P', hw', hsum', hnn', hP1', hP2',
    d1, d2, d3, d4, d5, d6, d7⟩ := ht
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  refine ⟨by positivity, by positivity, m + m', Fin.append (fun i => θ * w i) (fun i => η * w' i),
    Fin.append c c', Fin.append p p', Fin.append C C', Fin.append P P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact mul_nonneg hθ (hw i)
    · simp only [Fin.append_right]; exact mul_nonneg hη (hw' i)
  · have h1 := sum_append_w θ η w w' (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, hsum, hsum']; linarith
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hnn i
    · simp only [Fin.append_right]; exact hnn' i
  · rw [sum_append_w]
    simp only [Fin.append_left, Fin.append_right]
    calc _ ≤ θ * P₁ + η * P₁ := by gcongr
      _ = P₁ := by rw [← add_mul, hθη, one_mul]
  · rw [sum_append_w]
    simp only [Fin.append_left, Fin.append_right]
    calc _ ≤ θ * P₂ + η * P₂ := by gcongr
      _ = P₂ := by rw [← add_mul, hθη, one_mul]
  · beta_reduce at b1 b2 b3 b4 b5 b6 b7 d1 d2 d3 d4 d5 d6 d7 ⊢
    have e1 := mul_le_mul_of_nonneg_left b1 hθ
    have e2 := mul_le_mul_of_nonneg_left b2 hθ
    have e3 := mul_le_mul_of_nonneg_left b3 hθ
    have e4 := mul_le_mul_of_nonneg_left b4 hθ
    have e5 := mul_le_mul_of_nonneg_left b5 hθ
    have e6 := mul_le_mul_of_nonneg_left b6 hθ
    have e7 := mul_le_mul_of_nonneg_left b7 hθ
    have f1 := mul_le_mul_of_nonneg_left d1 hη
    have f2 := mul_le_mul_of_nonneg_left d2 hη
    have f3 := mul_le_mul_of_nonneg_left d3 hη
    have f4 := mul_le_mul_of_nonneg_left d4 hη
    have f5 := mul_le_mul_of_nonneg_left d5 hη
    have f6 := mul_le_mul_of_nonneg_left d6 hη
    have f7 := mul_le_mul_of_nonneg_left d7 hη
    simp only [sum_append_w, Fin.append_left, Fin.append_right]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A nonnegative point satisfying every nonnegative weighted-sum bound of the HK
region (up to any slack) lies in the closure of the HK region. -/
theorem mem_closure_of_weighted {a b P₁ P₂ : ℝ} {r : ℝ × ℝ} (hr1 : 0 ≤ r.1) (hr2 : 0 ≤ r.2)
    (hw : ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ δ > 0, ∃ s : ℝ × ℝ,
      InGaussianHKRegion a b P₁ P₂ s.1 s.2 ∧ μ₁ * r.1 + μ₂ * r.2 ≤ μ₁ * s.1 + μ₂ * s.2 + δ) :
    r ∈ closure {s : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ s.1 s.2} := by
  by_contra hn
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (hk_convex a b P₁ P₂).closure isClosed_closure hn
  have hfx : ∀ x : ℝ × ℝ, f x = f (1, 0) * x.1 + f (0, 1) * x.2 := by
    intro x
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm x.1, mul_comm x.2]
  set μ₁ := f (1, 0)
  set μ₂ := f (0, 1)
  obtain ⟨s, hs, hle⟩ := hw (max μ₁ 0) (max μ₂ 0) (le_max_right _ _) (le_max_right _ _)
    ((f r - u) / 2) (by linarith)
  have hs1 : 0 ≤ s.1 := hs.1
  have hs2 : 0 ≤ s.2 := hs.2.1
  let s' : ℝ × ℝ := (if 0 ≤ μ₁ then s.1 else 0, if 0 ≤ μ₂ then s.2 else 0)
  have hs' : InGaussianHKRegion a b P₁ P₂ s'.1 s'.2 := by
    refine hk_down hs ?_ ?_ ?_ ?_ <;> simp only [s'] <;> split_ifs <;> linarith
  have h1 := hf s' (subset_closure hs')
  have hfs' : f s' = max μ₁ 0 * s.1 + max μ₂ 0 * s.2 := by
    rw [hfx]
    simp only [s']
    split_ifs with h₁ h₂ h₂
    · rw [max_eq_left h₁, max_eq_left h₂]
    · rw [max_eq_left h₁, max_eq_right (le_of_not_ge h₂)]; ring
    · rw [max_eq_right (le_of_not_ge h₁), max_eq_left h₂]; ring
    · rw [max_eq_right (le_of_not_ge h₁), max_eq_right (le_of_not_ge h₂)]; ring
  have hfr : f r ≤ max μ₁ 0 * r.1 + max μ₂ 0 * r.2 := by
    rw [hfx]
    have := mul_le_mul_of_nonneg_right (le_max_left μ₁ 0) hr1
    have := mul_le_mul_of_nonneg_right (le_max_left μ₂ 0) hr2
    linarith
  linarith



section

lemma integrable_quad (A B C : ℝ) (hA : 0 < A) :
    Integrable (fun z : ℝ => Real.exp (-(A / 2) * z ^ 2 + B * z + C)) := by
  have h1 : Integrable (fun z : ℝ => Real.exp (-(A / 2) * z ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := (h1.comp_sub_right (B / A)).mul_const (Real.exp (B ^ 2 / (2 * A) + C))
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma integral_quad (A B C : ℝ) (hA : 0 < A) :
    ∫ z : ℝ, Real.exp (-(A / 2) * z ^ 2 + B * z + C) =
      Real.sqrt (2 * π / A) * Real.exp (B ^ 2 / (2 * A) + C) := by
  have hfun : (fun z : ℝ => Real.exp (-(A / 2) * z ^ 2 + B * z + C)) =
      fun z => Real.exp (-(A / 2) * (z - B / A) ^ 2) * Real.exp (B ^ 2 / (2 * A) + C) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hfun, integral_mul_const, integral_sub_right_eq_self (fun z => Real.exp (-(A / 2) * z ^ 2)),
    integral_gaussian]
  congr 2
  field_simp

lemma Acoef_pos {P s : ℝ} (hP : 0 ≤ P) (hs : 0 ≤ s) : 0 < (1 + s * P / (1 + P)) := by
  skip; positivity

lemma g1_mul_exp (P s x z : ℝ) (hP : 0 ≤ P) :
    ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - z ^ 2 / 2 + (x + z) ^ 2 / (2 * (1 + P)))) =
      (1 / Real.sqrt (2 * π)) * Real.exp (-((1 + s * P / (1 + P)) / 2) * z ^ 2 + (s * x / (1 + P)) * z +
        (s * Real.log (1 + P) / 2 + s * x ^ 2 / (2 * (1 + P)))) := by
  skip
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  have : (1 + P) ≠ 0 := by positivity
  field_simp
  ring

lemma coord_integral (P s x : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) :
    ∫ z : ℝ, ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - z ^ 2 / 2 + (x + z) ^ 2 / (2 * (1 + P)))) =
      Real.exp (s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x ^ 2) := by
  have hA := Acoef_pos hP hs
  simp_rw [g1_mul_exp P s x _ hP]
  rw [integral_const_mul, integral_quad _ _ _ hA]
  have h2pi : 0 < 2 * π := by positivity
  rw [Real.sqrt_div h2pi.le, show s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x ^ 2
      = (s * x / (1 + P)) ^ 2 / (2 * (1 + s * P / (1 + P))) + (s * Real.log (1 + P) / 2 + s * x ^ 2 / (2 * (1 + P)))
        + (- (Real.log ((1 + s * P / (1 + P))) / 2)) by skip; field_simp; ring]
  rw [Real.exp_add (_ + _), Real.exp_neg, show Real.log ((1 + s * P / (1 + P))) / 2 = Real.log (Real.sqrt ((1 + s * P / (1 + P)))) by
      rw [Real.log_sqrt hA.le]]
  rw [Real.exp_log (Real.sqrt_pos.mpr hA)]
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr h2pi
  field_simp

lemma coord_integrable (P s x : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) :
    Integrable (fun z : ℝ => ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - z ^ 2 / 2 + (x + z) ^ 2 / (2 * (1 + P))))) := by
  simp_rw [g1_mul_exp P s x _ hP]
  exact (integrable_quad _ _ _ (Acoef_pos hP hs)).const_mul _

lemma phi_mul_exp {n : ℕ} (P s : ℝ) (x z : Fin n → ℝ) :
    (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) = ∏ i, (((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) := by
  skip
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]

lemma nd_integral {n : ℕ} (P s : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) (x : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) =
      Real.exp (∑ i, (s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x i ^ 2)) := by
  simp_rw [phi_mul_exp]
  rw [volume_pi]
  rw [integral_fintype_prod_eq_prod (fun i z => ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - z ^ 2 / 2 + ((x i) + z) ^ 2 / (2 * (1 + P)))))]
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => coord_integral P s (x i) hP hs

lemma nd_integrable {n : ℕ} (P s : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P)))))) := by
  simp_rw [phi_mul_exp]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i z => ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) * Real.exp (s * (Real.log (1 + P) / 2 - z ^ 2 / 2 + ((x i) + z) ^ 2 / (2 * (1 + P)))))
    fun i => coord_integrable P s (x i) hP hs

lemma g1_eq (P x z : ℝ) (hP : 0 ≤ P) : ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) = ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((x + z) ^ 2) / (2 * (1 + P)))) * Real.exp ((Real.log (1 + P) / 2 - z ^ 2 / 2 + (x + z) ^ 2 / (2 * (1 + P)))) := by
  skip
  have h1 : 0 < 1 + P := by linarith
  rw [mul_assoc, ← Real.exp_add]
  rw [show -(x + z) ^ 2 / (2 * (1 + P)) + (Real.log (1 + P) / 2 - z ^ 2 / 2 + (x + z) ^ 2 / (2 * (1 + P)))
      = Real.log (Real.sqrt (1 + P)) + (-(z ^ 2) / 2) by rw [Real.log_sqrt h1.le]; ring]
  rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr h1), Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * π)]
  have : 0 < Real.sqrt (1 + P) := Real.sqrt_pos.mpr h1
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  field_simp

lemma phi_eq {n : ℕ} (P : ℝ) (hP : 0 ≤ P) (x z : Fin n → ℝ) :
    (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) = (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(((x + z) i) ^ 2) / (2 * (1 + P))))) * Real.exp ((∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) := by
  skip
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => g1_eq P (x i) (z i) hP

lemma gq_nonneg (P y : ℝ) : 0 ≤ ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P)))) := by skip; positivity
lemma g1_nonneg (z : ℝ) : 0 ≤ ((1 / Real.sqrt (2 * π)) * Real.exp (-(z ^ 2) / 2)) := by skip; positivity

lemma integral_gq (P : ℝ) (hP : 0 ≤ P) : ∫ y : ℝ, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P)))) = 1 := by
  skip
  rw [integral_const_mul]
  have h1 : 0 < 1 + P := by linarith
  simp_rw [show ∀ y : ℝ, -(y ^ 2) / (2 * (1 + P)) = -(1 / (2 * (1 + P))) * y ^ 2 by
    intro y; ring]
  rw [integral_gaussian]
  rw [show π / (1 / (2 * (1 + P))) = 2 * π * (1 + P) by field_simp]
  have : 0 < Real.sqrt (2 * π * (1 + P)) := Real.sqrt_pos.mpr (by positivity)
  field_simp

lemma integrable_gq (P : ℝ) (hP : 0 ≤ P) : Integrable (fun y : ℝ => ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P))))) := by
  skip
  have h1 : 0 < 1 + P := by linarith
  simp_rw [show ∀ y : ℝ, -(y ^ 2) / (2 * (1 + P)) = -(1 / (2 * (1 + P))) * y ^ 2 by
    intro y; ring]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma lintegral_q {n : ℕ} (P : ℝ) (hP : 0 ≤ P) :
    ∫⁻ y : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) = 1 := by
  have hint : Integrable (fun y : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) := by
    skip; rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ y => ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P))))) fun _ => integrable_gq P hP
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun i _ => gq_nonneg P (y i))]
  skip; rw [volume_pi, integral_fintype_prod_eq_prod (fun _ y => ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P)))))]
  rw [Finset.prod_eq_one fun i _ => integral_gq P hP, ENNReal.ofReal_one]

lemma phi_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) := Finset.prod_nonneg fun i _ => g1_nonneg _
lemma q_nonneg {n : ℕ} (P : ℝ) (y : Fin n → ℝ) : 0 ≤ (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P))))) :=
  Finset.prod_nonneg fun i _ => gq_nonneg _ _

lemma continuous_q {n : ℕ} (P : ℝ) : Continuous (fun y : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) := by
  skip; fun_prop

lemma continuous_tail {n : ℕ} (P s t : ℝ) (x : Fin n → ℝ) :
    Continuous (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t))) := by
  skip; fun_prop

lemma pointwise {n M : ℕ} (P s t : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s)
    (dec : (Fin n → ℝ) → Fin M) (m : Fin M) (x z : Fin n → ℝ) :
    (if dec (x + z) = m then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) ≤
      (if dec (x + z) = m then ENNReal.ofReal (Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(((x + z) i) ^ 2) / (2 * (1 + P)))))) else 0) +
        ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t))) := by
  split_ifs with h
  · rw [← ENNReal.ofReal_add (by have := q_nonneg P (x + z); positivity)
      (by have := phi_nonneg z; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hq := q_nonneg P (x + z)
    have hphi := phi_nonneg z
    by_cases hL : (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P)))) ≤ t
    · have : (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) ≤ Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(((x + z) i) ^ 2) / (2 * (1 + P))))) := by
        rw [phi_eq P hP x z, mul_comm (Real.exp t)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) hq
      have : 0 ≤ (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t)) := by positivity
      linarith
    · push Not at hL
      have h1 : 1 ≤ Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      have : (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) ≤ (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t)) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hphi h1
      have : 0 ≤ Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(((x + z) i) ^ 2) / (2 * (1 + P))))) := by positivity
      linarith
  · exact zero_le

lemma tail_lintegral {n : ℕ} (P s t : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) (x : Fin n → ℝ) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + P))))) * Real.exp (-(s * t))) =
      ENNReal.ofReal (Real.exp (∑ i, (s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 +
        (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x i ^ 2)) * Real.exp (-(s * t))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((nd_integrable P s hP hs x).mul_const _)
    (Filter.Eventually.of_forall fun z => by have := phi_nonneg z; positivity)]
  rw [integral_mul_const, nd_integral P s hP hs x]

lemma core {n M : ℕ} (P s t : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) (x : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec) :
    ∑ m, ∫⁻ z : Fin n → ℝ, (if dec (x m + z) = m then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) ≤
      ENNReal.ofReal (Real.exp t) + ∑ m, ENNReal.ofReal (Real.exp (∑ i, (s * Real.log (1 + P) / 2
        - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x m i ^ 2)) * Real.exp (-(s * t))) := by
  have hmeas : ∀ m : Fin M, Measurable (fun y : Fin n → ℝ =>
      if dec y = m then ENNReal.ofReal (Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) else 0) := fun m =>
    Measurable.ite (hdec (measurableSet_singleton m))
      (ENNReal.measurable_ofReal.comp ((continuous_const.mul (continuous_q P)).measurable))
      measurable_const
  calc ∑ m, ∫⁻ z : Fin n → ℝ, (if dec (x m + z) = m then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)
      ≤ ∑ m, ((∫⁻ z : Fin n → ℝ, (if dec (x m + z) = m then
            ENNReal.ofReal (Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(((x m + z) i) ^ 2) / (2 * (1 + P)))))) else 0)) +
          ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (s * (∑ i, (Real.log (1 + P) / 2 - (z i) ^ 2 / 2 + (((x m) i) + (z i)) ^ 2 / (2 * (1 + P))))) *
            Real.exp (-(s * t)))) := by
        gcongr with m
        rw [← lintegral_add_right _ (continuous_tail P s t (x m)).measurable.ennreal_ofReal]
        exact lintegral_mono fun z => pointwise P s t hP hs dec m (x m) z
    _ = (∑ m, ∫⁻ y : Fin n → ℝ, (if dec y = m then ENNReal.ofReal (Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) else 0)) +
          ∑ m, ENNReal.ofReal (Real.exp (∑ i, (s * Real.log (1 + P) / 2
            - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x m i ^ 2)) * Real.exp (-(s * t))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [tail_lintegral P s t hP hs (x m)]
        congr 1
        exact lintegral_add_left_eq_self
          (fun y => if dec y = m then ENNReal.ofReal (Real.exp t * (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) else 0) (x m)
    _ = ENNReal.ofReal (Real.exp t) + ∑ m, ENNReal.ofReal (Real.exp (∑ i, (s * Real.log (1 + P) / 2
            - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x m i ^ 2)) * Real.exp (-(s * t))) := by
        congr 1
        rw [← lintegral_finsetSum _ fun m _ => hmeas m]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos t).le]
        rw [lintegral_const_mul _ (continuous_q P).measurable.ennreal_ofReal,
          lintegral_q P hP, mul_one]

lemma f_bound (P s : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) :
    -(Real.log ((1 + s * P / (1 + P))) / 2) + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * P ≤ s ^ 2 := by
  have h1 : 0 < 1 + P := by linarith
  set u := s * P / (1 + P) with hu
  have hu0 : 0 ≤ u := by positivity
  have hus : u ≤ s := by
    rw [hu, div_le_iff₀ h1]; nlinarith
  have hA : (1 + s * P / (1 + P)) = 1 + u := rfl
  have hlog : u / (1 + u) ≤ Real.log ((1 + s * P / (1 + P))) := by
    have := Real.one_sub_inv_le_log_of_pos (Acoef_pos hP hs)
    rw [hA] at this ⊢
    have : u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp; ring
    linarith
  have hk : (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * P = u / 2 + s ^ 2 * (P / ((1 + u) * (1 + P) ^ 2)) / 2 := by
    skip; rw [hA, hu]; field_simp
  have hfrac : P / ((1 + u) * (1 + P) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg P]
  have hq : u / 2 - u / (1 + u) / 2 ≤ s ^ 2 / 2 := by
    have : u / 2 - u / (1 + u) / 2 = u ^ 2 / (1 + u) / 2 := by field_simp; ring
    rw [this]
    have : u ^ 2 / (1 + u) ≤ u ^ 2 := div_le_self (sq_nonneg u) (by linarith)
    nlinarith
  have : s ^ 2 * (P / ((1 + u) * (1 + P) ^ 2)) ≤ s ^ 2 := by
    have := sq_nonneg s; nlinarith
  rw [hk]; linarith

lemma msg_bound {n : ℕ} (P s : ℝ) (hP : 0 ≤ P) (hs : 0 ≤ s) (x : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 ≤ n * P) :
    ∑ i, (s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 + (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x i ^ 2) ≤
      n * (s * (Real.log (1 + P) / 2) + s ^ 2) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hk : 0 ≤ (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) := by skip; have := Acoef_pos hP hs; positivity
  have := f_bound P s hP hs
  have h2 : (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * ∑ i, x i ^ 2 ≤ (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * (n * P) := mul_le_mul_of_nonneg_left hx hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Single-user AWGN converse, information-spectrum form: for rate above capacity and `n` large,
every code with power constraint has average success probability at most `1/2`. -/
theorem su_converse (P R : ℝ) (hP : 0 ≤ P) (hR : Real.log (1 + P) / 2 < R * Real.log 2) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ M : ℕ, (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ M →
      ∀ x : Fin M → Fin n → ℝ, (∀ m, ∑ i, x m i ^ 2 ≤ n * P) →
      ∀ dec : (Fin n → ℝ) → Fin M, Measurable dec →
      ∑ m, ∫⁻ z : Fin n → ℝ, (if dec (x m + z) = m then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) ≤
        ENNReal.ofReal ((M : ℝ) / 2) := by
  set δ := R * Real.log 2 - Real.log (1 + P) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set s := min 1 (δ / 2) with hsdef
  have hs0 : 0 < s := lt_min one_pos (by linarith)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ δ / 2 := min_le_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⌈5 * Real.log 2 / (s * δ / 2)⌉₊ + 1, fun n hn M hM x hx dec hdec => ?_⟩
  have hn' : 5 * Real.log 2 / (s * δ / 2) ≤ n := by
    have := Nat.le_ceil (5 * Real.log 2 / (s * δ / 2))
    have : (⌈5 * Real.log 2 / (s * δ / 2)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hpow : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := by positivity
  have hMpos : (0 : ℝ) < M := by linarith
  set t := Real.log ((M : ℝ) / 4) with ht
  have het : Real.exp t = (M : ℝ) / 4 := Real.exp_log (by positivity)
  have hlogM : (n : ℝ) * R * Real.log 2 - 3 * Real.log 2 ≤ t := by
    rw [ht]
    have h8 : (2 : ℝ) ^ ((n : ℝ) * R) / 8 ≤ (M : ℝ) / 4 := by linarith
    have := Real.log_le_log (by positivity) h8
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at this
    have h83 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hexp : ∀ m, Real.exp (∑ i, (s * Real.log (1 + P) / 2 - Real.log ((1 + s * P / (1 + P))) / 2 +
      (s / (2 * (1 + P)) + s ^ 2 / (2 * (1 + s * P / (1 + P)) * (1 + P) ^ 2)) * x m i ^ 2)) * Real.exp (-(s * t)) ≤ 1 / 4 := by
    intro m
    rw [← Real.exp_add]
    have hb := msg_bound P s hP hs0.le (x m) (hx m)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : (n : ℝ) * (s * (Real.log (1 + P) / 2) + s ^ 2) + -(s * t) ≤ -(2 * Real.log 2) := by
      have e1 : s * t ≥ s * ((n : ℝ) * R * Real.log 2 - 3 * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogM hs0.le
      have e2 : (n : ℝ) * (s * δ / 2) ≥ 5 * Real.log 2 := by
        rw [div_le_iff₀ (by positivity)] at hn'; linarith
      have e3 : s ^ 2 ≤ s * (δ / 2) := by nlinarith
      have e4 : (n : ℝ) * s ^ 2 ≤ n * (s * (δ / 2)) := mul_le_mul_of_nonneg_left e3 hn0
      have e5 : s * (3 * Real.log 2) ≤ 3 * Real.log 2 := by nlinarith
      nlinarith
    calc Real.exp (_ + -(s * t)) ≤ Real.exp (-(2 * Real.log 2)) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = 1 / 4 := by
          rw [Real.exp_neg, show 2 * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
          norm_num
  calc _ ≤ _ := core P s t hP hs0.le x dec hdec
    _ ≤ ENNReal.ofReal (Real.exp t) + ∑ _m : Fin M, ENNReal.ofReal (1 / 4) := by
        gcongr with m; exact hexp m
    _ = ENNReal.ofReal ((M : ℝ) / 2) := by
        rw [het, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end

section

lemma prod_pdf_eq_phi {n : ℕ} (z : Fin n → ℝ) : ∏ i, gaussianPdf1D 1 (z i) = (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) := by
  skip; refine Finset.prod_congr rfl fun i _ => ?_
  unfold gaussianPdf1D; simp

lemma phi_eq_q0 {n : ℕ} (z : Fin n → ℝ) : (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) = (∏ i, ((1 / Real.sqrt (2 * π * (1 + 0))) * Real.exp (-((z i) ^ 2) / (2 * (1 + 0))))) := by
  skip; refine Finset.prod_congr rfl fun i _ => ?_
  skip; simp

lemma lintegral_phi {n : ℕ} : ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) = 1 := by
  simp_rw [phi_eq_q0]; exact lintegral_q 0 le_rfl

lemma continuous_phi {n : ℕ} : Continuous (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) := by
  skip; fun_prop

lemma floor_half (y : ℝ) (hy : 1 ≤ y) : y / 2 ≤ (Nat.max 1 (Nat.floor y) : ℕ) := by
  have h1 : (Nat.floor y : ℝ) ≤ (Nat.max 1 (Nat.floor y) : ℕ) := by
    exact_mod_cast le_max_right 1 (Nat.floor y)
  have h2 : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor y) : ℕ) := by
    exact_mod_cast le_max_left 1 (Nat.floor y)
  have h3 := Nat.lt_floor_add_one y
  by_cases hy2 : y < 2
  · linarith
  · push Not at hy2; linarith

/-- error of receiver 1 alone: if `S` is the receiver-1 success probability (a genie gives it `m₂`),
the joint error probability is at least `1 - S`. -/
lemma err_ge {n M₁ M₂ : ℕ} (a b : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂) (h1 : Measurable dec₁)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    1 - (∫⁻ z : Fin n → ℝ, (if (fun y => dec₁ (fun i => y i + a * enc₂ m₂ i)) (enc₁ m₁ + z) = m₁
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)).toReal ≤
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
  simp_rw [prod_pdf_eq_phi]
  set Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => enc₁ m₁ i + a * enc₂ m₂ i + z i with hY
  have hYc : Continuous Y := by rw [hY]; fun_prop
  have hS : ∀ z : Fin n → ℝ, (fun y : Fin n → ℝ => dec₁ (fun i => y i + a * enc₂ m₂ i)) (enc₁ m₁ + z)
      = dec₁ (Y z) := by
    intro z; simp only [hY]; congr 1; funext i; simp only [Pi.add_apply]; ring
  simp_rw [hS]
  have hmeasS : MeasurableSet {z : Fin n → ℝ | dec₁ (Y z) = m₁} :=
    (h1.comp hYc.measurable) (measurableSet_singleton m₁)
  set S := ∫⁻ z : Fin n → ℝ, (if dec₁ (Y z) = m₁ then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hSdef
  set F := ∫⁻ z : Fin n → ℝ, (if dec₁ (Y z) = m₁ then 0 else ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))))) with hFdef
  have hSF : S + F = 1 := by
    rw [hSdef, hFdef, ← lintegral_add_left]
    · rw [← lintegral_phi (n := n)]; congr 1; funext z; split_ifs <;> simp
    · exact Measurable.ite hmeasS continuous_phi.measurable.ennreal_ofReal measurable_const
  have hSfin : S ≠ ⊤ := by
    intro h; rw [h, top_add] at hSF; exact ENNReal.top_ne_one hSF
  have hFfin : F ≠ ⊤ := by
    intro h; rw [h, add_top] at hSF; exact ENNReal.top_ne_one hSF
  have hreal : S.toReal + F.toReal = 1 := by
    rw [← ENNReal.toReal_add hSfin hFfin, hSF]; simp
  have hFle : F ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      (if dec₁ (Y z₁) ≠ m₁ ∨ dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) else 0) := by
    rw [hFdef]
    refine lintegral_mono fun z₁ => ?_
    by_cases hd : dec₁ (Y z₁) = m₁
    · simp [hd]
    · simp only [hd, if_false]
      calc ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) = ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) := by
            simp_rw [ENNReal.ofReal_mul (phi_nonneg z₁)]
            rw [lintegral_const_mul _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi, mul_one]
        _ ≤ _ := lintegral_mono fun z₂ => by simp [hd]
  have htot : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      (if dec₁ (Y z₁) ≠ m₁ ∨ dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) else 0)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    calc _ ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) := by
          refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
          split_ifs <;> simp
      _ = 1 := by
          simp_rw [ENNReal.ofReal_mul (phi_nonneg _)]
          simp_rw [lintegral_const_mul _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi,
            mul_one]
          exact lintegral_phi
  have := (ENNReal.toReal_le_toReal hFfin htot).mpr hFle
  simp only [hY] at this ⊢
  linarith

end

section

/-- Converse box bound for user 1 of the Gaussian IC: every achievable `R₁` is at most the
single-user capacity `½ log₂ (1 + P₁)`. -/
theorem ic_R1_le (a b P₁ P₂ R₁ R₂ : ℝ) (hP₁ : 0 ≤ P₁)
    (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) : R₁ ≤ log2 (1 + P₁) / 2 := by
  by_contra hlt
  push Not at hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR : Real.log (1 + P₁) / 2 < R₁ * Real.log 2 := by
    unfold log2 at hlt
    rw [div_div, div_lt_iff₀ (by positivity)] at hlt; linarith
  obtain ⟨hR₁, hR₂, hach⟩ := h
  obtain ⟨N0, hN0⟩ := su_converse P₁ R₁ hP₁ hR
  obtain ⟨N, hN⟩ := hach (1 / 4) (by norm_num)
  have hN' := hN (max N N0) (le_max_left _ _)
  set n := max N N0 with hn
  dsimp only at hN'
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) with hM₁
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) with hM₂
  obtain ⟨enc₁, enc₂, dec₁, dec₂, hd₁, hd₂, hp₁, hp₂, havg⟩ := hN'
  have hM₁pos : (1 : ℝ) ≤ M₁ := by exact_mod_cast le_max_left 1 _
  have hM₂pos : (1 : ℝ) ≤ M₂ := by exact_mod_cast le_max_left 1 _
  have hM₁big : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ M₁ :=
    floor_half _ (Real.one_le_rpow (by norm_num) (by positivity))
  -- receiver-1 success with genie m₂
  set S : Fin M₁ → Fin M₂ → ENNReal := fun m₁ m₂ =>
    ∫⁻ z : Fin n → ℝ, (if (fun y => dec₁ (fun i => y i + a * enc₂ m₂ i)) (enc₁ m₁ + z) = m₁
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hSdef
  have hSsum : ∀ m₂ : Fin M₂, ∑ m₁, (S m₁ m₂).toReal ≤ (M₁ : ℝ) / 2 := by
    intro m₂
    have hdec' : Measurable (fun y : Fin n → ℝ => dec₁ (fun i => y i + a * enc₂ m₂ i)) :=
      hd₁.comp (by fun_prop)
    have := hN0 n (le_max_right _ _) M₁ hM₁big enc₁ hp₁ _ hdec'
    have hfin : ∀ m₁, S m₁ m₂ ≠ ⊤ := fun m₁ =>
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ?_)
        (Finset.single_le_sum (f := fun m => S m m₂) (fun _ _ => zero_le) (Finset.mem_univ m₁))
    · rw [← ENNReal.toReal_sum fun m₁ _ => hfin m₁]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← lintegral_phi (n := n)]
      exact lintegral_mono fun z => by split_ifs <;> simp
  have herr := fun m₁ m₂ => err_ge a b enc₁ enc₂ dec₁ dec₂ hd₁ m₁ m₂
  have hlow : (M₁ : ℝ) * M₂ / 2 ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
    calc (M₁ : ℝ) * M₂ / 2 ≤ ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, (1 - (S m₁ m₂).toReal) := by
          simp_rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have : ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, (S m₁ m₂).toReal ≤ ∑ _m₂ : Fin M₂, (M₁ : ℝ) / 2 :=
            Finset.sum_le_sum fun m₂ _ => hSsum m₂
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          nlinarith
      _ ≤ _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => herr m₁ m₂
  have hMM : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; positivity
  have : (1 : ℝ) / 2 ≤ (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
    rw [one_div_mul_eq_div, le_div_iff₀ hMM]; push_cast; linarith
  linarith

end

section

lemma err_ge2 {n M₁ M₂ : ℕ} (a b : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂) (h2 : Measurable dec₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    1 - (∫⁻ z : Fin n → ℝ, (if (fun y => dec₂ (fun i => b * enc₁ m₁ i + y i)) (enc₂ m₂ + z) = m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)).toReal ≤
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
  simp_rw [prod_pdf_eq_phi]
  set Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => b * enc₁ m₁ i + enc₂ m₂ i + z i with hY
  have hYc : Continuous Y := by rw [hY]; fun_prop
  have hS : ∀ z : Fin n → ℝ, (fun y : Fin n → ℝ => dec₂ (fun i => b * enc₁ m₁ i + y i)) (enc₂ m₂ + z)
      = dec₂ (Y z) := by
    intro z; simp only [hY]; congr 1; funext i; simp only [Pi.add_apply]; ring
  simp_rw [hS]
  have hmeasS : MeasurableSet {z : Fin n → ℝ | dec₂ (Y z) = m₂} :=
    (h2.comp hYc.measurable) (measurableSet_singleton m₂)
  set S := ∫⁻ z : Fin n → ℝ, (if dec₂ (Y z) = m₂ then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hSdef
  set F := ∫⁻ z : Fin n → ℝ, (if dec₂ (Y z) = m₂ then 0 else ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))))) with hFdef
  have hFm : Measurable (fun z : Fin n → ℝ => if dec₂ (Y z) = m₂ then 0 else ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))))) :=
    Measurable.ite hmeasS measurable_const continuous_phi.measurable.ennreal_ofReal
  have hSF : S + F = 1 := by
    rw [hSdef, hFdef, ← lintegral_add_right _ hFm]
    rw [← lintegral_phi (n := n)]; congr 1; funext z; split_ifs <;> simp
  have hSfin : S ≠ ⊤ := by
    intro h; rw [h, top_add] at hSF; exact ENNReal.top_ne_one hSF
  have hFfin : F ≠ ⊤ := by
    intro h; rw [h, add_top] at hSF; exact ENNReal.top_ne_one hSF
  have hreal : S.toReal + F.toReal = 1 := by
    rw [← ENNReal.toReal_add hSfin hFfin, hSF]; simp
  have hFle : F ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨ dec₂ (Y z₂) ≠ m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) else 0) := by
    calc F = ∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) * F := by
          rw [lintegral_mul_const _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi, one_mul]
      _ = ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) *
            (if dec₂ (Y z₂) = m₂ then 0 else ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2))))) := by
          congr 1; funext z₁; rw [hFdef, lintegral_const_mul _ hFm]
      _ ≤ _ := by
          refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
          by_cases hd : dec₂ (Y z₂) = m₂
          · simp [hd]
          · simp only [hd, if_false, ne_eq, not_false_eq_true, or_true, if_true]
            rw [ENNReal.ofReal_mul (phi_nonneg z₁)]
  have htot : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨ dec₂ (Y z₂) ≠ m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) else 0)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
    calc _ ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) := by
          refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
          split_ifs <;> simp
      _ = 1 := by
          simp_rw [ENNReal.ofReal_mul (phi_nonneg _)]
          simp_rw [lintegral_const_mul _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi,
            mul_one]
          exact lintegral_phi
  have := (ENNReal.toReal_le_toReal hFfin htot).mpr hFle
  simp only [hY] at this ⊢
  linarith

theorem ic_R2_le (a b P₁ P₂ R₁ R₂ : ℝ) (hP₂ : 0 ≤ P₂)
    (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) : R₂ ≤ log2 (1 + P₂) / 2 := by
  by_contra hlt
  push Not at hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR : Real.log (1 + P₂) / 2 < R₂ * Real.log 2 := by
    unfold log2 at hlt
    rw [div_div, div_lt_iff₀ (by positivity)] at hlt; linarith
  obtain ⟨hR₁, hR₂, hach⟩ := h
  obtain ⟨N0, hN0⟩ := su_converse P₂ R₂ hP₂ hR
  obtain ⟨N, hN⟩ := hach (1 / 4) (by norm_num)
  have hN' := hN (max N N0) (le_max_left _ _)
  set n := max N N0 with hn
  dsimp only at hN'
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) with hM₁
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) with hM₂
  obtain ⟨enc₁, enc₂, dec₁, dec₂, hd₁, hd₂, hp₁, hp₂, havg⟩ := hN'
  have hM₁pos : (1 : ℝ) ≤ M₁ := by exact_mod_cast le_max_left 1 _
  have hM₂pos : (1 : ℝ) ≤ M₂ := by exact_mod_cast le_max_left 1 _
  have hM₂big : (2 : ℝ) ^ ((n : ℝ) * R₂) / 2 ≤ M₂ :=
    floor_half _ (Real.one_le_rpow (by norm_num) (by positivity))
  set S : Fin M₁ → Fin M₂ → ENNReal := fun m₁ m₂ =>
    ∫⁻ z : Fin n → ℝ, (if (fun y => dec₂ (fun i => b * enc₁ m₁ i + y i)) (enc₂ m₂ + z) = m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hSdef
  have hSsum : ∀ m₁ : Fin M₁, ∑ m₂, (S m₁ m₂).toReal ≤ (M₂ : ℝ) / 2 := by
    intro m₁
    have hdec' : Measurable (fun y : Fin n → ℝ => dec₂ (fun i => b * enc₁ m₁ i + y i)) :=
      hd₂.comp (by fun_prop)
    have := hN0 n (le_max_right _ _) M₂ hM₂big enc₂ hp₂ _ hdec'
    have hfin : ∀ m₂, S m₁ m₂ ≠ ⊤ := fun m₂ => by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← lintegral_phi (n := n)]
      exact lintegral_mono fun z => by split_ifs <;> simp
    rw [← ENNReal.toReal_sum fun m₂ _ => hfin m₂]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have herr := fun m₁ m₂ => err_ge2 a b enc₁ enc₂ dec₁ dec₂ hd₂ m₁ m₂
  have hlow : (M₁ : ℝ) * M₂ / 2 ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
    calc (M₁ : ℝ) * M₂ / 2 ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (1 - (S m₁ m₂).toReal) := by
          simp_rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (S m₁ m₂).toReal ≤ ∑ _m₁ : Fin M₁, (M₂ : ℝ) / 2 :=
            Finset.sum_le_sum fun m₁ _ => hSsum m₁
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          nlinarith
      _ ≤ _ := Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => herr m₁ m₂
  have hMM : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; positivity
  have : (1 : ℝ) / 2 ≤ (1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)).toReal := by
    rw [one_div_mul_eq_div, le_div_iff₀ hMM]; push_cast; linarith
  linarith

end

section

lemma log2_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos one_lt_two).le

end

section
open ProbabilityTheory

lemma g1_eq_pdf (t : ℝ) : ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) = gaussianPDFReal 0 1 t := by
  rw [gaussianPDFReal_def]; skip; simp

lemma integral_g1_mul (f : ℝ → ℝ) : ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * f t = ∫ t, f t ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [g1_eq_pdf, smul_eq_mul]

lemma integrable_g1_pow (k : ℕ) : Integrable (fun t : ℝ => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ k) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (k : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)).const_mul (1 / Real.sqrt (2 * π))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.rpow_natCast]
  skip
  rw [show -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2) / 2 by ring]
  ring

lemma integrable_g1 : Integrable (fun t : ℝ => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2))) := by
  simpa using integrable_g1_pow 0

lemma g1_m0 : ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) = 1 := by
  have := integral_g1_mul (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp

lemma g1_m1 : ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t = 0 := by
  rw [integral_g1_mul (fun t => t)]
  exact integral_id_gaussianReal

lemma g1_m2 : ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 2 = 1 := by
  rw [integral_g1_mul (fun t => t ^ 2)]
  have h := variance_eq_integral (X := id) (μ := gaussianReal 0 1) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  rw [← h]; simp

lemma g1_ell (S x : ℝ) (hS : 0 ≤ S) :
    ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (Real.log (1 + S) / 2 - t ^ 2 / 2 + (x + t) ^ 2 / (2 * (1 + S))) = Real.log (1 + S) / 2 - 1 / 2 + (x ^ 2 + 1) / (2 * (1 + S)) := by
  have h1 : (0:ℝ) < 1 + S := by linarith
  have hfun : (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (Real.log (1 + S) / 2 - t ^ 2 / 2 + (x + t) ^ 2 / (2 * (1 + S)))) = fun t =>
      (Real.log (1 + S) / 2 + x ^ 2 / (2 * (1 + S))) * ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) + (x / (1 + S)) * (((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 1) +
        (-1 / 2 + 1 / (2 * (1 + S))) * (((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 2) := by
    funext t; skip; field_simp; ring
  rw [hfun, integral_add, integral_add,
    integral_const_mul (Real.log (1 + S) / 2 + x ^ 2 / (2 * (1 + S))) (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2))),
    integral_const_mul (x / (1 + S)) (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 1),
    integral_const_mul (-1 / 2 + 1 / (2 * (1 + S))) (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 2), g1_m0]
  · simp_rw [pow_one]; rw [g1_m1, g1_m2]; field_simp; ring
  · exact integrable_g1.const_mul _
  · exact (integrable_g1_pow 1).const_mul _
  · exact (integrable_g1.const_mul _).add ((integrable_g1_pow 1).const_mul _)
  · exact (integrable_g1_pow 2).const_mul _

lemma integrable_g1_ell (S x : ℝ) (hS : 0 ≤ S) : Integrable (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (Real.log (1 + S) / 2 - t ^ 2 / 2 + (x + t) ^ 2 / (2 * (1 + S)))) := by
  have h1 : (0:ℝ) < 1 + S := by linarith
  have hfun : (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (Real.log (1 + S) / 2 - t ^ 2 / 2 + (x + t) ^ 2 / (2 * (1 + S)))) = fun t =>
      (Real.log (1 + S) / 2 + x ^ 2 / (2 * (1 + S))) * ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) + (x / (1 + S)) * (((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 1) +
        (-1 / 2 + 1 / (2 * (1 + S))) * (((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * t ^ 2) := by
    funext t; skip; field_simp; ring
  rw [hfun]
  exact ((integrable_g1.const_mul _).add ((integrable_g1_pow 1).const_mul _)).add
    ((integrable_g1_pow 2).const_mul _)

lemma phi_mul_coord {n : ℕ} (i : Fin n) (f : ℝ → ℝ) (z : Fin n → ℝ) :
    (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * f (z i) = ∏ j, (((1 / Real.sqrt (2 * π)) * Real.exp (-((z j) ^ 2) / 2)) * (if j = i then f (z j) else 1)) := by
  rw [Finset.prod_mul_distrib (f := fun j => ((1 / Real.sqrt (2 * π)) * Real.exp (-((z j) ^ 2) / 2))) (g := fun j => if j = i then f (z j) else 1),
    Finset.prod_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, if_true]
  try rfl

lemma integrable_phi_coord {n : ℕ} (i : Fin n) (f : ℝ → ℝ)
    (hf : Integrable (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * f t)) :
    Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * f (z i)) := by
  simp_rw [phi_mul_coord i f]
  rw [volume_pi]
  refine Integrable.fintype_prod (f := fun j t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (if j = i then f t else 1)) fun j => ?_
  by_cases hj : j = i
  · simpa [hj] using hf
  · simpa [hj] using integrable_g1

lemma integral_phi_coord {n : ℕ} (i : Fin n) (f : ℝ → ℝ) :
    ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * f (z i) = ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * f t := by
  simp_rw [phi_mul_coord i f]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun j t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (if j = i then f t else 1))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp only [hj, if_false, mul_one]; exact g1_m0
  · intro h; exact absurd (Finset.mem_univ i) h

lemma integral_phi_ell {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (x : Fin n → ℝ) (i : Fin n) :
    ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + S))) =
      Real.log (1 + S) / 2 - 1 / 2 + (x i ^ 2 + 1) / (2 * (1 + S)) := by
  have h : ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + S))) = ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * (Real.log (1 + S) / 2 - t ^ 2 / 2 + ((x i) + t) ^ 2 / (2 * (1 + S))) :=
    integral_phi_coord i (fun t => (Real.log (1 + S) / 2 - t ^ 2 / 2 + ((x i) + t) ^ 2 / (2 * (1 + S))))
  rw [h, g1_ell S _ hS]

lemma integrable_phi_L {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + S))))) := by
  skip; simp_rw [Finset.mul_sum]
  exact integrable_finset_sum _ fun i _ =>
    integrable_phi_coord i (fun t => (Real.log (1 + S) / 2 - t ^ 2 / 2 + ((x i) + t) ^ 2 / (2 * (1 + S)))) (integrable_g1_ell S (x i) hS)

lemma integral_phi_L {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (x : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + S)))) =
      n * (Real.log (1 + S) / 2 - 1 / 2) + (∑ i, x i ^ 2 + n) / (2 * (1 + S)) := by
  skip; simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ =>
    integrable_phi_coord i (fun t => (Real.log (1 + S) / 2 - t ^ 2 / 2 + ((x i) + t) ^ 2 / (2 * (1 + S)))) (integrable_g1_ell S (x i) hS)]
  simp_rw [integral_phi_ell S hS x]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

lemma integrable_phi {n : ℕ} : Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) := by
  skip; rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2))) fun _ => integrable_g1

lemma integral_phi {n : ℕ} : ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) = 1 := by
  skip; rw [volume_pi, integral_fintype_prod_eq_prod (fun _ t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)))]
  exact Finset.prod_eq_one fun i _ => g1_m0

lemma integrable_q {n : ℕ} (P : ℝ) (hP : 0 ≤ P) : Integrable (fun y : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P)))))) := by
  skip; rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ y => ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P))))) fun _ => integrable_gq P hP

lemma integral_q {n : ℕ} (P : ℝ) (hP : 0 ≤ P) : ∫ y : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-((y i) ^ 2) / (2 * (1 + P))))) = 1 := by
  skip; rw [volume_pi, integral_fintype_prod_eq_prod (fun _ y => ((1 / Real.sqrt (2 * π * (1 + P))) * Real.exp (-(y ^ 2) / (2 * (1 + P)))))]
  exact Finset.prod_eq_one fun i _ => integral_gq P hP

/-- the pointwise inequality behind the Fano-free converse (from `1 - w ≤ exp (-w)`). -/
lemma ff_pointwise (φ Λ c a : ℝ) (hφ : 0 ≤ φ) (hc : 0 < c) (ha : a = 0 ∨ a = 1) :
    (φ - φ * Real.exp (-Λ)) + a * (φ * Real.log c - (c - 1) * (φ * Real.exp (-Λ))) ≤ φ * Λ := by
  have key : ∀ w : ℝ, 1 - Real.exp (-w) ≤ w := fun w => by
    have := Real.add_one_le_exp (-w); linarith
  rcases ha with rfl | rfl
  · have := key Λ
    nlinarith [Real.exp_pos (-Λ)]
  · have := key (Λ - Real.log c)
    rw [neg_sub, Real.exp_sub, Real.exp_log hc] at this
    have h2 : Real.exp (Real.log c - Λ) = c * Real.exp (-Λ) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc]
    rw [Real.exp_sub, Real.exp_log hc] at h2
    have h3 : c / Real.exp Λ = c * Real.exp (-Λ) := by rw [Real.exp_neg]; ring
    rw [h3] at this
    nlinarith [Real.exp_pos (-Λ)]

lemma ff_pointwise_ite (φ Λ c : ℝ) (hφ : 0 ≤ φ) (hc : 0 < c) (h : Prop) [Decidable h] :
    (φ - φ * Real.exp (-Λ)) + (if h then φ * Real.log c - (c - 1) * (φ * Real.exp (-Λ)) else 0) ≤
      φ * Λ := by
  split_ifs
  · simpa using ff_pointwise φ Λ c 1 hφ hc (Or.inr rfl)
  · simpa using ff_pointwise φ Λ c 0 hφ hc (Or.inl rfl)

lemma integrable_ite_of {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Integrable f)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (p : (Fin n → ℝ) → Prop) [DecidablePred p]
    (hp : ∀ z, p z ↔ z ∈ A) : Integrable (fun z => if p z then f z else 0) := by
  refine (hf.indicator hA).congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases h : p z
  · rw [if_pos h, Set.indicator_of_mem ((hp z).mp h)]
  · rw [if_neg h, Set.indicator_of_notMem (fun hm => h ((hp z).mpr hm))]

lemma phi_mul_exp_neg {n : ℕ} (S : ℝ) (hS : 0 ≤ S) (x z : Fin n → ℝ) :
    (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * Real.exp (-(∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + ((x i) + (z i)) ^ 2 / (2 * (1 + S))))) = (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x + z) i) ^ 2) / (2 * (1 + S))))) := by
  rw [phi_eq S hS x z, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Fano-free weak converse** for a Gaussian channel with `ι`-indexed codewords `u k`, reference
mean `μ` and reference variance `1 + S`. -/
theorem ff_converse {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (S : ℝ) (hS : 0 ≤ S)
    (u : ι → Fin n → ℝ) (μ : Fin n → ℝ) (dec : (Fin n → ℝ) → ι) (hdec : Measurable dec) :
    (∑ k, ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0)) * Real.log (Fintype.card ι)
      - (Fintype.card ι - 1) ≤
      ∑ k, (n * (Real.log (1 + S) / 2 - 1 / 2) + (∑ i, (u k i - μ i) ^ 2 + n) / (2 * (1 + S))) := by
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set x : ι → Fin n → ℝ := fun k i => u k i - μ i with hx
  have hux : ∀ k z, u k + z = (x k + z) + μ := by
    intro k z; funext i; simp only [hx, Pi.add_apply]; ring
  have hAm : ∀ k, MeasurableSet {z : Fin n → ℝ | dec (u k + z) = k} := fun k =>
    (hdec.comp (measurable_const.add measurable_id)) (measurableSet_singleton k)
  -- per-message lower bound
  have hlow : ∀ k, (∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0)) * Real.log K
      - (K - 1) * ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0) ≤
      ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + (((x k) i) + (z i)) ^ 2 / (2 * (1 + S)))) := by
    intro k
    have hqi : Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S)))))) := (integrable_q S hS).comp_add_left _
    have hi1 : Integrable (fun z : Fin n → ℝ => if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) :=
      integrable_ite_of integrable_phi (hAm k) _ fun z => Iff.rfl
    have hi2 : Integrable (fun z : Fin n → ℝ => if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0) :=
      integrable_ite_of hqi (hAm k) _ fun z => Iff.rfl
    have hA1 : Integrable (fun z : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) - (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S)))))) := integrable_phi.sub hqi
    have hA2 : Integrable (fun z : Fin n → ℝ =>
        (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) * Real.log K -
          (K - 1) * (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0)) :=
      (hi1.mul_const (Real.log K)).sub (hi2.const_mul (K - 1))
    have hmono := integral_mono (μ := volume) (hA1.add hA2) (integrable_phi_L S hS (x k)) (fun z => by
        have := ff_pointwise_ite ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) ((∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + (((x k) i) + (z i)) ^ 2 / (2 * (1 + S))))) K (phi_nonneg z) (by linarith)
          (dec (u k + z) = k)
        rw [phi_mul_exp_neg S hS] at this
        refine le_trans (le_of_eq ?_) this
        simp only [Pi.add_apply]
        split_ifs <;> ring)
    have e1 : ∫ z : Fin n → ℝ, (((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) - (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S)))))) +
        ((if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) * Real.log K -
          (K - 1) * (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0))) =
        (∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0)) * Real.log K
          - (K - 1) * ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0) := by
      rw [integral_add hA1 hA2, integral_sub integrable_phi hqi, integral_sub (hi1.mul_const _)
        (hi2.const_mul _), integral_phi, integral_add_left_eq_self (fun y : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-((y i) ^ 2) / (2 * (1 + S)))))), integral_q S hS,
        integral_mul_const, integral_const_mul]
      ring
    have : ∫ z : Fin n → ℝ, (((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) - (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S)))))) +
        ((if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) * Real.log K -
          (K - 1) * (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0))) ≤
        ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + (((x k) i) + (z i)) ^ 2 / (2 * (1 + S)))) := hmono
    rw [e1] at this
    linarith
  -- the reference masses of the decoding sets sum to one
  have hsum : ∑ k, ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0) = 1 := by
    have htr : ∀ k, ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0) =
        ∫ y : Fin n → ℝ, (if dec (y + μ) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-((y i) ^ 2) / (2 * (1 + S))))) else 0) := by
      intro k
      simp_rw [hux k]
      exact integral_add_left_eq_self (fun y => if dec (y + μ) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-((y i) ^ 2) / (2 * (1 + S))))) else 0) (x k)
    simp_rw [htr]
    rw [← integral_finset_sum _ fun k _ => integrable_ite_of (integrable_q S hS)
      (A := {y : Fin n → ℝ | dec (y + μ) = k})
      ((hdec.comp (measurable_id.add measurable_const)) (measurableSet_singleton k))
      (fun y => dec (y + μ) = k) fun z => Iff.rfl]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact integral_q S hS
  calc (∑ k, ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0)) * Real.log K - (K - 1)
      = ∑ k, ((∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0)) * Real.log K
          - (K - 1) * ∫ z : Fin n → ℝ, (if dec (u k + z) = k then (∏ i, ((1 / Real.sqrt (2 * π * (1 + S))) * Real.exp (-(((x k + z) i) ^ 2) / (2 * (1 + S))))) else 0)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ k, ∫ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∑ i, (Real.log (1 + S) / 2 - (z i) ^ 2 / 2 + (((x k) i) + (z i)) ^ 2 / (2 * (1 + S)))) := Finset.sum_le_sum fun k _ => hlow k
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_phi_L S hS (x k)]

lemma gv_nonneg (v t : ℝ) : 0 ≤ ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(t ^ 2) / (2 * v))) := by skip; positivity
lemma psi_nonneg {n : ℕ} (v : ℝ) (w : Fin n → ℝ) : 0 ≤ (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v)))) :=
  Finset.prod_nonneg fun i _ => gv_nonneg _ _

lemma g1_mul_gv (c v x t : ℝ) (hv : 0 < v) (hcv : c ^ 2 + v = 1) :
    ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((x - c * t) ^ 2) / (2 * v))) = (1 / Real.sqrt (2 * π)) * (1 / Real.sqrt (2 * π * v)) *
      Real.exp (-((1 / v) / 2) * t ^ 2 + (c * x / v) * t + (-(x ^ 2) / (2 * v))) := by
  skip
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp
  linear_combination (-(t ^ 2) / 1) * hcv

lemma conv1 (c v x : ℝ) (hv : 0 < v) (hcv : c ^ 2 + v = 1) :
    ∫ t, ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((x - c * t) ^ 2) / (2 * v))) = ((1 / Real.sqrt (2 * π)) * Real.exp (-(x ^ 2) / 2)) := by
  simp_rw [g1_mul_gv c v x _ hv hcv]
  rw [integral_const_mul, integral_quad _ _ _ (by positivity)]
  skip
  have h2v : 0 < 2 * π * v := by positivity
  rw [show 2 * π / (1 / v) = 2 * π * v by field_simp]
  have hs : 0 < Real.sqrt (2 * π * v) := Real.sqrt_pos.mpr h2v
  have e : (c * x / v) ^ 2 / (2 * (1 / v)) + -(x ^ 2) / (2 * v) = -(x ^ 2) / 2 := by
    field_simp; linear_combination (x ^ 2) * hcv
  rw [e]
  field_simp

lemma integrable_conv1 (c v x : ℝ) (hv : 0 < v) (hcv : c ^ 2 + v = 1) :
    Integrable (fun t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((x - c * t) ^ 2) / (2 * v)))) := by
  simp_rw [g1_mul_gv c v x _ hv hcv]
  exact (integrable_quad _ _ _ (by positivity)).const_mul _

lemma conv_n {n : ℕ} (c v : ℝ) (hv : 0 < v) (hcv : c ^ 2 + v = 1) (y : Fin n → ℝ) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v))))) = ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((y i) ^ 2) / 2)))) := by
  have hprod : ∀ z : Fin n → ℝ, (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v)))) =
      ∏ i, (((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((y i - c * z i) ^ 2) / (2 * v)))) := by
    intro z; skip; rw [← Finset.prod_mul_distrib]; simp
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [volume_pi, integral_fintype_prod_eq_prod (fun i t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((y i - c * t) ^ 2) / (2 * v))))]
    congr 1; skip
    exact Finset.prod_congr rfl fun i _ => conv1 c v (y i) hv hcv
  · rw [volume_pi]
    exact Integrable.fintype_prod (f := fun i t => ((1 / Real.sqrt (2 * π)) * Real.exp (-(t ^ 2) / 2)) * ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((y i - c * t) ^ 2) / (2 * v))))
      fun i => integrable_conv1 c v (y i) hv hcv
  · exact Filter.Eventually.of_forall fun z =>
      Finset.prod_nonneg fun i _ => mul_nonneg (g1_nonneg _) (gv_nonneg _ _)

lemma continuous_psi {n : ℕ} (v : ℝ) : Continuous (fun w : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) := by
  skip; fun_prop

/-- Gaussian convolution: adding independent `N(0, v)` noise to `c • Z`, `c ^ 2 + v = 1`, gives `N(0, 1)`. -/
lemma conv_lintegral {n : ℕ} (c v : ℝ) (hv : 0 < v) (hcv : c ^ 2 + v = 1)
    (f : (Fin n → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ w : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) * ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f (c • z + w)
      = ∫⁻ y : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((y i) ^ 2) / 2)))) * f y := by
  have hpsi := (continuous_psi (n := n) v).measurable
  have hphi := (continuous_phi (n := n)).measurable
  calc _ = ∫⁻ w : Fin n → ℝ, ∫⁻ z : Fin n → ℝ,
        ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) * (ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f (c • z + w)) := by
        congr 1; funext w
        rw [lintegral_const_mul]
        exact hphi.ennreal_ofReal.mul (hf.comp ((measurable_id.const_smul c).add_const w))
    _ = ∫⁻ z : Fin n → ℝ, ∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) * (ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f (c • z + w)) := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        apply Measurable.mul (hpsi.ennreal_ofReal.comp measurable_fst)
        apply Measurable.mul (hphi.ennreal_ofReal.comp measurable_snd)
        exact hf.comp ((measurable_snd.const_smul c).add measurable_fst)
    _ = ∫⁻ z : Fin n → ℝ, ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v))))) * (ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f y) := by
        congr 1; funext z
        have := lintegral_add_left_eq_self (μ := volume)
          (fun y : Fin n → ℝ => ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v))))) * (ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f y))
          (c • z)
        simp only [add_sub_cancel_left] at this
        exact this
    _ = ∫⁻ y : Fin n → ℝ, ∫⁻ z : Fin n → ℝ,
        ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v))))) * (ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) * f y) := by
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        apply Measurable.mul
        · exact hpsi.ennreal_ofReal.comp (measurable_snd.sub (measurable_fst.const_smul c))
        · exact (hphi.ennreal_ofReal.comp measurable_fst).mul (hf.comp measurable_snd)
    _ = ∫⁻ y : Fin n → ℝ, (∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(((y - c • z) i) ^ 2) / (2 * v)))))) * f y := by
        congr 1; funext y
        rw [← lintegral_mul_const]
        · congr 1; funext z
          rw [ENNReal.ofReal_mul (phi_nonneg z)]; ring
        · exact (hphi.mul (hpsi.comp (measurable_const.sub (measurable_id.const_smul c)))).ennreal_ofReal
    _ = _ := by
        congr 1; funext y; rw [conv_n c v hv hcv y]

lemma integral_gv (v : ℝ) (hv : 0 < v) : ∫ t, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(t ^ 2) / (2 * v))) = 1 := by
  skip
  rw [integral_const_mul]
  simp_rw [show ∀ y : ℝ, -(y ^ 2) / (2 * v) = -(1 / (2 * v)) * y ^ 2 by intro y; ring]
  rw [integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp]
  have : 0 < Real.sqrt (2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  field_simp

lemma integrable_gv (v : ℝ) (hv : 0 < v) : Integrable (fun t => ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(t ^ 2) / (2 * v)))) := by
  skip
  simp_rw [show ∀ y : ℝ, -(y ^ 2) / (2 * v) = -(1 / (2 * v)) * y ^ 2 by intro y; ring]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma lintegral_psi {n : ℕ} (v : ℝ) (hv : 0 < v) :
    ∫⁻ w : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) = 1 := by
  have hint : Integrable (fun w : Fin n → ℝ => (∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) := by
    skip; rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ t => ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(t ^ 2) / (2 * v)))) fun _ => integrable_gv v hv
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun w => psi_nonneg v w)]
  skip; rw [volume_pi, integral_fintype_prod_eq_prod (fun _ t => ((1 / Real.sqrt (2 * π * v)) * Real.exp (-(t ^ 2) / (2 * v))))]
  rw [Finset.prod_eq_one fun i _ => integral_gv v hv, ENNReal.ofReal_one]

lemma exists_le_psi_avg {n : ℕ} (v : ℝ) (hv : 0 < v) (G : (Fin n → ℝ) → ENNReal)
    (hG : Measurable G) : ∃ w, G w ≤ ∫⁻ w, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))) * G w := by
  have hm : Measurable (fun w : Fin n → ℝ => ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v)))))) :=
    (continuous_psi v).measurable.ennreal_ofReal
  haveI : IsProbabilityMeasure (volume.withDensity (fun w : Fin n → ℝ => ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_psi v hv]⟩
  obtain ⟨w, hw⟩ := exists_le_lintegral (μ := volume.withDensity
    (fun w : Fin n → ℝ => ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π * v)) * Real.exp (-((w i) ^ 2) / (2 * v))))))) hG.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hG] at hw
  exact ⟨w, hw⟩

/-- receiver-1 error alone is at most the joint error. -/
lemma e1_le_joint {n M₁ M₂ : ℕ} (a b : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ∫⁻ z : Fin n → ℝ, (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z i) ≠ m₁
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) ≤
      ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0) := by
  simp_rw [prod_pdf_eq_phi]
  refine lintegral_mono fun z₁ => ?_
  by_cases hd : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) = m₁
  · simp [hd]
  · simp only [hd, if_true, ne_eq, not_false_eq_true, true_or]
    calc ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) = ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) := by
          simp_rw [ENNReal.ofReal_mul (phi_nonneg z₁)]
          rw [lintegral_const_mul _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi, mul_one]
      _ ≤ _ := le_rfl

lemma e2_le_joint {n M₁ M₂ : ℕ} (a b : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂) (hd₂ : Measurable dec₂)
    (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ∫⁻ z : Fin n → ℝ, (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z i) ≠ m₂
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) ≤
      ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0) := by
  simp_rw [prod_pdf_eq_phi]
  have hFm : Measurable (fun z : Fin n → ℝ => if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z i) ≠ m₂
      then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) := by
    refine Measurable.ite ?_ continuous_phi.measurable.ennreal_ofReal measurable_const
    exact ((hd₂.comp (by fun_prop)) (measurableSet_singleton m₂)).compl
  calc _ = ∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) * ∫⁻ z : Fin n → ℝ,
        (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z i) ≠ m₂ then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) := by
        rw [lintegral_mul_const _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi, one_mul]
    _ = ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2)))) *
        (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂ then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) else 0) := by
        congr 1; funext z₁; rw [lintegral_const_mul _ hFm]
    _ ≤ _ := by
        refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
        by_cases hd : dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) = m₂
        · simp [hd]
        · simp only [hd, ne_eq, not_false_eq_true, if_true, or_true]
          rw [ENNReal.ofReal_mul (phi_nonneg z₁)]

/-- Receiver 1 can decode both messages when `1 ≤ a`: it simulates receiver 2 by adding
independent Gaussian noise of variance `1 - 1/a²` (derandomized by averaging). -/
lemma rx1_joint_bound {n M₁ M₂ : ℕ} (a b : ℝ) (ha : 1 ≤ a) (enc₁ : Fin M₁ → Fin n → ℝ)
    (enc₂ : Fin M₂ → Fin n → ℝ) (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (hd₁ : Measurable dec₁) (hd₂ : Measurable dec₂) :
    ∃ D : (Fin n → ℝ) → Fin M₁ × Fin M₂, Measurable D ∧
      (Fintype.card (Fin M₁ × Fin M₂) : ENNReal) ≤
        (∑ k : Fin M₁ × Fin M₂, ∫⁻ z : Fin n → ℝ,
            (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
        ∑ k : Fin M₁ × Fin M₂,
          ((∫⁻ z : Fin n → ℝ, (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1
              then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
           ∫⁻ z : Fin n → ℝ, (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + z i) ≠ k.2
              then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) := by
  have ha0 : 0 < a := by linarith
  set c : ℝ := 1 / a with hc
  set G : (Fin n → ℝ) → ENNReal := fun w => ∑ k : Fin M₁ × Fin M₂, ∫⁻ z : Fin n → ℝ,
    (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) ≠ k.2
      then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hG
  set E2 : ENNReal := ∑ k : Fin M₁ × Fin M₂, ∫⁻ z : Fin n → ℝ,
    (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + z i) ≠ k.2 then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)
    with hE2
  have hf : ∀ k : Fin M₁ × Fin M₂, Measurable (fun y : Fin n → ℝ =>
      if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + y i) ≠ k.2 then (1 : ENNReal) else 0) := by
    intro k
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((hd₂.comp (by fun_prop)) (measurableSet_singleton k.2)).compl
  have hw : ∃ w, G w ≤ E2 := by
    rcases eq_or_lt_of_le ha with ha1 | ha1
    · refine ⟨0, le_of_eq ?_⟩
      rw [hG, hE2]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; funext z
      have : (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + (0 : Fin n → ℝ) i)) =
          fun i => b * enc₁ k.1 i + enc₂ k.2 i + z i := by
        funext i; rw [hc, ← ha1]; simp
      rw [this]
    · set v : ℝ := 1 - c ^ 2 with hv
      have hc1 : c < 1 := by rw [hc, div_lt_one ha0]; exact ha1
      have hc0 : 0 < c := by rw [hc]; positivity
      have hvpos : 0 < v := by rw [hv]; nlinarith
      have hcv : c ^ 2 + v = 1 := by rw [hv]; ring
      have hGk : ∀ k : Fin M₁ × Fin M₂, ∀ w : Fin n → ℝ, (∫⁻ z : Fin n → ℝ,
          (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) ≠ k.2
            then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) =
          ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) *
            (fun y : Fin n → ℝ => if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + y i) ≠ k.2
              then (1 : ENNReal) else 0) (c • z + w) := by
        intro k w; congr 1; funext z
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      have hGm : Measurable G := by
        rw [hG]
        refine Finset.measurable_sum _ fun k _ => ?_
        simp_rw [hGk k]
        refine Measurable.lintegral_prod_right' (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-(((p.2) i) ^ 2) / 2)))) * (fun y : Fin n → ℝ =>
            if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + y i) ≠ k.2 then (1 : ENNReal) else 0)
            (c • p.2 + p.1)) ?_
        exact (continuous_phi.measurable.ennreal_ofReal.comp measurable_snd).mul
          ((hf k).comp ((measurable_snd.const_smul c).add measurable_fst))
      obtain ⟨w, hwle⟩ := exists_le_psi_avg v hvpos G hGm
      refine ⟨w, hwle.trans (le_of_eq ?_)⟩
      rw [hG, hE2]
      simp_rw [Finset.mul_sum]
      rw [lintegral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [hGk k]
        rw [conv_lintegral c v hvpos hcv _ (hf k)]
        congr 1; funext y; split_ifs <;> simp
      · intro k _
        refine ((continuous_psi v).measurable.ennreal_ofReal).mul ?_
        have := hGm
        simp_rw [hGk k]
        exact Measurable.lintegral_prod_right' (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-(((p.2) i) ^ 2) / 2)))) * (fun y : Fin n → ℝ =>
            if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + y i) ≠ k.2 then (1 : ENNReal) else 0)
            (c • p.2 + p.1))
          ((continuous_phi.measurable.ennreal_ofReal.comp measurable_snd).mul
            ((hf k).comp ((measurable_snd.const_smul c).add measurable_fst)))
  obtain ⟨w, hwle⟩ := hw
  set D : (Fin n → ℝ) → Fin M₁ × Fin M₂ := fun y =>
    (dec₁ y, dec₂ (fun i => (y i - enc₁ (dec₁ y) i) / a + w i + b * enc₁ (dec₁ y) i)) with hD
  have he : ∀ i, Measurable (fun y : Fin n → ℝ => enc₁ (dec₁ y) i) := fun i =>
    (measurable_of_countable (fun m => enc₁ m i)).comp hd₁
  have hDm : Measurable D := by
    refine hd₁.prodMk (hd₂.comp (measurable_pi_lambda _ fun i => ?_))
    exact ((((measurable_pi_apply i).sub (he i)).div_const a).add_const (w i)).add
      ((he i).const_mul b)
  refine ⟨D, hDm, ?_⟩
  -- pointwise union bound
  have hpt : ∀ (k : Fin M₁ × Fin M₂) (z : Fin n → ℝ), ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) ≤
      (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) +
      (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1 then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) +
      (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) ≠ k.2
        then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) := by
    intro k z
    have hy : ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) =
        fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i := rfl
    by_cases h1 : dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) = k.1
    · have hsim : (fun i => ((fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) i - enc₁ k.1 i) / a + w i
          + b * enc₁ k.1 i) = fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i) := by
        funext i; rw [hc]; field_simp; ring
      by_cases h2 : dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) = k.2
      · have : D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k := by
          rw [hy, hD]; simp only [h1]; rw [hsim, h2]
        simp only [this, if_true, ne_eq]
        exact le_add_right (le_add_right le_rfl)
      · simp only [h2, ne_eq, not_false_eq_true, if_true]
        exact le_add_self
    · simp only [h1, ne_eq, not_false_eq_true, if_true]
      exact le_add_right le_add_self
  have hAm : ∀ k : Fin M₁ × Fin M₂, Measurable (fun z : Fin n → ℝ =>
      if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) :=
    fun k => Measurable.ite ((hDm.comp (measurable_const.add measurable_id)) (measurableSet_singleton k))
      continuous_phi.measurable.ennreal_ofReal measurable_const
  have hBm : ∀ k : Fin M₁ × Fin M₂, Measurable (fun z : Fin n → ℝ =>
      if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1 then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) :=
    fun k => Measurable.ite (((hd₁.comp (by fun_prop)) (measurableSet_singleton k.1)).compl)
      continuous_phi.measurable.ennreal_ofReal measurable_const
  have hk : ∀ k : Fin M₁ × Fin M₂, (1 : ENNReal) ≤
      (∫⁻ z : Fin n → ℝ, (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
      (∫⁻ z : Fin n → ℝ, (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
      ∫⁻ z : Fin n → ℝ, (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) ≠ k.2
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) := by
    intro k
    have hAB : Measurable (fun z : Fin n → ℝ =>
        (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) +
        (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1 then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) :=
      (hAm k).add (hBm k)
    calc (1 : ENNReal) = ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) := lintegral_phi.symm
      _ ≤ _ := lintegral_mono fun z => hpt k z
      _ = _ := by rw [lintegral_add_left hAB, lintegral_add_left (hAm k)]
  calc (Fintype.card (Fin M₁ × Fin M₂) : ENNReal) = ∑ _k : Fin M₁ × Fin M₂, (1 : ENNReal) := by simp
    _ ≤ ∑ k : Fin M₁ × Fin M₂, ((∫⁻ z : Fin n → ℝ, (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
      (∫⁻ z : Fin n → ℝ, (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
      ∫⁻ z : Fin n → ℝ, (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + (c * z i + w i)) ≠ k.2
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) := Finset.sum_le_sum fun k _ => hk k
    _ = _ + G w := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ + E2 := by gcongr
    _ = _ := by
        rw [hE2]; simp only [Finset.sum_add_distrib]; ring

lemma sum_sub_mean_sq {M : ℕ} (f : Fin M → ℝ) :
    ∑ m, (f m - (1 / (M : ℝ)) * ∑ j, f j) ^ 2 ≤ ∑ m, f m ^ 2 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set t := ∑ j, f j with ht
  have : ∑ m, (f m - (1 / (M : ℝ)) * t) ^ 2 = ∑ m, f m ^ 2 - t ^ 2 / M := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [this]
  have : 0 ≤ t ^ 2 / M := by positivity
  linarith

lemma sum_sub_mean {M : ℕ} (f : Fin M → ℝ) :
    ∑ m, (f m - (1 / (M : ℝ)) * ∑ j, f j) = 0 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma pair_sq {M₁ M₂ : ℕ} (d₁ : Fin M₁ → ℝ) (d₂ : Fin M₂ → ℝ) (a : ℝ)
    (h₁ : ∑ m, d₁ m = 0) :
    ∑ k : Fin M₁ × Fin M₂, (d₁ k.1 + a * d₂ k.2) ^ 2 =
      M₂ * ∑ m, d₁ m ^ 2 + a ^ 2 * (M₁ * ∑ m, d₂ m ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [add_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∑ x : Fin M₁, ∑ y : Fin M₂, 2 * d₁ x * (a * d₂ y) = 0 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum, h₁]; ring
  rw [this]
  simp_rw [mul_pow]
  rw [add_zero]; simp only [Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

/-- average power of the superposed codewords `x₁ + a x₂` around their mean. -/
lemma superpos_power {n M₁ M₂ : ℕ} (a P₁ P₂ : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ)
    (enc₂ : Fin M₂ → Fin n → ℝ) (hp₁ : ∀ m, ∑ i, enc₁ m i ^ 2 ≤ n * P₁)
    (hp₂ : ∀ m, ∑ i, enc₂ m i ^ 2 ≤ n * P₂) :
    ∑ k : Fin M₁ × Fin M₂, ∑ i, ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) i -
      ((1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i))) ^ 2 ≤
      (Fintype.card (Fin M₁ × Fin M₂) : ℝ) * n * (P₁ + a ^ 2 * P₂) := by
  rw [Finset.sum_comm]
  have hi : ∀ i, ∑ k : Fin M₁ × Fin M₂, ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) i -
      ((1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i))) ^ 2 ≤
      M₂ * ∑ m, enc₁ m i ^ 2 + a ^ 2 * (M₁ * ∑ m, enc₂ m i ^ 2) := by
    intro i
    have e : ∀ k : Fin M₁ × Fin M₂, ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) i -
        ((1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i))) =
        (enc₁ k.1 i - (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i) +
          a * (enc₂ k.2 i - (1 / (M₂ : ℝ)) * ∑ j, enc₂ j i) := by intro k; ring
    simp_rw [e]
    refine (le_of_eq (pair_sq (fun m => enc₁ m i - (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i)
      (fun m => enc₂ m i - (1 / (M₂ : ℝ)) * ∑ j, enc₂ j i) a
      (sum_sub_mean (fun m => enc₁ m i)))).trans ?_
    have h1 : ∑ m, (enc₁ m i - (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i) ^ 2 ≤ ∑ m, enc₁ m i ^ 2 :=
      sum_sub_mean_sq (fun m => enc₁ m i)
    have h2 : ∑ m, (enc₂ m i - (1 / (M₂ : ℝ)) * ∑ j, enc₂ j i) ^ 2 ≤ ∑ m, enc₂ m i ^ 2 :=
      sum_sub_mean_sq (fun m => enc₂ m i)
    have hM1 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
    have hM2 : (0 : ℝ) ≤ M₂ := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hM2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM1) (sq_nonneg a)
    linarith
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (f := fun i m => enc₁ m i ^ 2), Finset.sum_comm (f := fun i m => enc₂ m i ^ 2)]
  have s1 : ∑ m, ∑ i, enc₁ m i ^ 2 ≤ M₁ * (n * P₁) := by
    refine (Finset.sum_le_sum fun m _ => hp₁ m).trans (le_of_eq ?_)
    simp
  have s2 : ∑ m, ∑ i, enc₂ m i ^ 2 ≤ M₂ * (n * P₂) := by
    refine (Finset.sum_le_sum fun m _ => hp₂ m).trans (le_of_eq ?_)
    simp
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hM1 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
  have hM2 : (0 : ℝ) ≤ M₂ := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left s1 hM2
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 hM1) (sq_nonneg a)
  nlinarith

lemma joint_le_one {n M₁ M₂ : ℕ} (a b : ℝ) (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
              ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)) ≤ 1 := by
  simp_rw [prod_pdf_eq_phi]
  calc _ ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₁ i) ^ 2) / 2))) * (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z₂ i) ^ 2) / 2)))) := by
        refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
        split_ifs <;> simp
    _ = 1 := by
        simp_rw [ENNReal.ofReal_mul (phi_nonneg _)]
        simp_rw [lintegral_const_mul _ continuous_phi.measurable.ennreal_ofReal, lintegral_phi, mul_one]
        exact lintegral_phi

lemma final_arith (K Lg n ε R' C' Psum : ℝ) (hK1 : 1 ≤ K) (hlogK0 : 0 ≤ Lg)
    (hPsum : K * (1 - 2 * ε) ≤ Psum) (hmain : Psum * Lg - (K - 1) ≤ K * n * C')
    (hlogK : n * R' - 2 * Real.log 2 ≤ Lg) (h12 : 1 - 2 * ε = (R' + C') / (2 * R'))
    (hR0 : 0 < R') (hRC : C' < R') (hC0 : 0 ≤ C') (hn0 : 0 ≤ n)
    (hn' : 2 * (1 + 2 * Real.log 2) < n * (R' - C')) : False := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKpos : 0 < K := by linarith
  have h1 : K * (1 - 2 * ε) * Lg ≤ Psum * Lg := mul_le_mul_of_nonneg_right hPsum hlogK0
  have hstep : K * ((1 - 2 * ε) * Lg - 1 - n * C') ≤ 0 := by nlinarith
  have hstep' : (1 - 2 * ε) * Lg - 1 ≤ n * C' := by
    by_contra hc; push Not at hc
    have : 0 < K * ((1 - 2 * ε) * Lg - 1 - n * C') := mul_pos hKpos (by linarith)
    linarith
  have h12' : 0 < 1 - 2 * ε := by rw [h12]; positivity
  have h12'' : 1 - 2 * ε ≤ 1 := by
    rw [h12, div_le_one (by positivity)]; linarith
  have h3 := mul_le_mul_of_nonneg_left hlogK h12'.le
  have hkey : (1 - 2 * ε) * (n * R') = n * (R' + C') / 2 := by
    rw [h12]; field_simp
  have h4 : (1 - 2 * ε) * (2 * Real.log 2) ≤ 2 * Real.log 2 := by nlinarith
  nlinarith

/-- **Sum-rate converse at receiver 1** for `1 ≤ a` (Sato): receiver 1 can decode both messages. -/
theorem ic_sum_rx1 (a b P₁ P₂ R₁ R₂ : ℝ) (ha : 1 ≤ a) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) : R₁ + R₂ ≤ log2 (1 + P₁ + a ^ 2 * P₂) / 2 := by
  by_contra hlt
  push Not at hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set S : ℝ := P₁ + a ^ 2 * P₂ with hSdef
  have hS : 0 ≤ S := by positivity
  set C' : ℝ := Real.log (1 + S) / 2 with hC'
  have hC0 : 0 ≤ C' := by rw [hC']; have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + S); linarith
  set R' : ℝ := (R₁ + R₂) * Real.log 2 with hR'
  have hRC : C' < R' := by
    unfold log2 at hlt
    rw [div_div, div_lt_iff₀ (by positivity)] at hlt
    rw [hC', hR', hSdef, ← add_assoc]; linarith
  have hR0 : 0 < R' := lt_of_le_of_lt hC0 hRC
  set ε : ℝ := (R' - C') / (4 * R') with hε
  have hε0 : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  have h12 : 1 - 2 * ε = (R' + C') / (2 * R') := by rw [hε]; field_simp; ring
  obtain ⟨hR₁, hR₂, hach⟩ := h
  obtain ⟨N, hN⟩ := hach ε hε0
  have hN' := hN (max N (⌈2 * (1 + 2 * Real.log 2) / (R' - C')⌉₊ + 1)) (le_max_left _ _)
  set n := max N (⌈2 * (1 + 2 * Real.log 2) / (R' - C')⌉₊ + 1) with hn
  dsimp only at hN'
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) with hM₁
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) with hM₂
  obtain ⟨enc₁, enc₂, dec₁, dec₂, hd₁, hd₂, hp₁, hp₂, havg⟩ := hN'
  have hM₁1 : 1 ≤ M₁ := le_max_left 1 _
  have hM₂1 : 1 ≤ M₂ := le_max_left 1 _
  have hM₁big : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ M₁ :=
    floor_half _ (Real.one_le_rpow (by norm_num) (by positivity))
  have hM₂big : (2 : ℝ) ^ ((n : ℝ) * R₂) / 2 ≤ M₂ :=
    floor_half _ (Real.one_le_rpow (by norm_num) (by positivity))
  haveI : Nonempty (Fin M₁ × Fin M₂) := ⟨(⟨0, hM₁1⟩, ⟨0, hM₂1⟩)⟩
  obtain ⟨D, hD, hbound⟩ := rx1_joint_bound a b ha enc₁ enc₂ dec₁ dec₂ hd₁ hd₂
  set K : ℝ := (Fintype.card (Fin M₁ × Fin M₂) : ℝ) with hK
  have hKeq : K = (M₁ : ℝ) * M₂ := by rw [hK]; simp
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKeq]; have : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁1
    have : (1 : ℝ) ≤ M₂ := by exact_mod_cast hM₂1
    nlinarith
  -- joint error terms
  set J : Fin M₁ × Fin M₂ → ENNReal := fun k => ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
    (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z₁ i) ≠ k.1 ∨
        dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + z₂ i) ≠ k.2
      then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
        ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0) with hJ
  have hJ1 : ∀ k, J k ≤ 1 := fun k => joint_le_one a b enc₁ enc₂ dec₁ dec₂ k.1 k.2
  have hJfin : ∀ k, J k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hJ1 k)
  have hJsum : ∑ k, (J k).toReal ≤ K * ε := by
    have : ∑ k : Fin M₁ × Fin M₂, (J k).toReal = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (J (m₁, m₂)).toReal :=
      Fintype.sum_prod_type _
    rw [this]
    have hKpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; rw [← hKeq]; linarith
    rw [one_div_mul_eq_div, div_le_iff₀ hKpos] at havg
    rw [hKeq]; push_cast at havg; linarith
  -- success terms
  set T : Fin M₁ × Fin M₂ → ENNReal := fun k => ∫⁻ z : Fin n → ℝ,
    (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0) with hT
  have hT1 : ∀ k, T k ≤ 1 := fun k => by
    rw [hT, ← lintegral_phi (n := n)]; exact lintegral_mono fun z => by split_ifs <;> simp
  have hTfin : ∀ k, T k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.one_ne_top (hT1 k)
  have hTreal : ∀ k, (T k).toReal = ∫ z : Fin n → ℝ,
      (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) := by
    intro k
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => by
      split_ifs; exacts [phi_nonneg z, le_rfl])]
    · rw [hT]; dsimp only; congr 1; congr 1; funext z; split_ifs <;> simp
    · exact (Measurable.ite ((hD.comp (measurable_const.add measurable_id))
        (measurableSet_singleton k)) continuous_phi.measurable measurable_const).aestronglyMeasurable
  -- e1, e2 ≤ J
  have he : ∀ k : Fin M₁ × Fin M₂,
      (∫⁻ z : Fin n → ℝ, (if dec₁ (fun i => enc₁ k.1 i + a * enc₂ k.2 i + z i) ≠ k.1
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) +
      (∫⁻ z : Fin n → ℝ, (if dec₂ (fun i => b * enc₁ k.1 i + enc₂ k.2 i + z i) ≠ k.2
          then ENNReal.ofReal ((∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2)))) else 0)) ≤ 2 * J k := fun k => by
    rw [two_mul (J k)]
    exact add_le_add (e1_le_joint a b enc₁ enc₂ dec₁ dec₂ k.1 k.2)
      (e2_le_joint a b enc₁ enc₂ dec₁ dec₂ hd₂ k.1 k.2)
  have hKle : ((Fintype.card (Fin M₁ × Fin M₂) : ℕ) : ENNReal) ≤ ∑ k, T k + ∑ k, 2 * J k :=
    hbound.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => he k))
  have hTs : ∑ k, T k ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ => hTfin k
  have hJs : ∑ k, 2 * J k ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k _ => ENNReal.mul_ne_top (by norm_num) (hJfin k)
  have hKreal : K ≤ ∑ k, (T k).toReal + 2 * ∑ k, (J k).toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr ⟨hTs, hJs⟩)).mpr hKle
    rw [ENNReal.toReal_add hTs hJs, ENNReal.toReal_sum fun k _ => hTfin k,
      ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (by norm_num) (hJfin k)] at this
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at this
    rw [Finset.mul_sum]; rw [hK]; exact this
  have hPsum : K * (1 - 2 * ε) ≤ ∑ k, ∫ z : Fin n → ℝ,
      (if D ((fun i => enc₁ k.1 i + a * enc₂ k.2 i) + z) = k then (∏ i, ((1 / Real.sqrt (2 * π)) * Real.exp (-((z i) ^ 2) / 2))) else 0) := by
    simp_rw [← hTreal]; nlinarith
  -- the Fano-free converse
  have hff := ff_converse (ι := Fin M₁ × Fin M₂) S hS (fun k i => enc₁ k.1 i + a * enc₂ k.2 i)
    (fun i => (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i)) D hD
  have hpow := superpos_power a P₁ P₂ enc₁ enc₂ hp₁ hp₂
  rw [← hK] at hff hpow
  set B : ℝ := ∑ k : Fin M₁ × Fin M₂, ∑ i, ((fun k i => enc₁ k.1 i + a * enc₂ k.2 i) k i -
        (fun i => (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i)) i) ^ 2
    with hB
  have hBle : B ≤ K * n * S := by rw [hB, hSdef]; exact hpow
  have hrhs : ∑ k : Fin M₁ × Fin M₂, ((n : ℝ) * (Real.log (1 + S) / 2 - 1 / 2) +
      (∑ i, ((fun k i => enc₁ k.1 i + a * enc₂ k.2 i) k i -
        (fun i => (1 / (M₁ : ℝ)) * ∑ j, enc₁ j i + a * ((1 / (M₂ : ℝ)) * ∑ j, enc₂ j i)) i) ^ 2 + n) /
        (2 * (1 + S))) ≤ K * n * C' := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hK,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hK, ← hB]
    have h1S : (0 : ℝ) < 2 * (1 + S) := by positivity
    have hKn : 0 ≤ K * n := by positivity
    rw [hC']
    have : (B + K * n) / (2 * (1 + S)) ≤ K * n / 2 := by
      rw [div_le_iff₀ h1S]; nlinarith
    nlinarith
  have hmain := hff.trans hrhs
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlogK : (n : ℝ) * R' - 2 * Real.log 2 ≤ Real.log K := by
    have hprod : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4 ≤ K := by
      rw [hKeq, mul_add, Real.rpow_add (by norm_num)]
      have := mul_le_mul hM₁big hM₂big (by positivity) (by positivity)
      linarith
    have := Real.log_le_log (by positivity) hprod
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
    rw [hR']; push_cast at this; linarith
  have hn' : 2 * (1 + 2 * Real.log 2) / (R' - C') < n := by
    have := Nat.le_ceil (2 * (1 + 2 * Real.log 2) / (R' - C'))
    have : (⌈2 * (1 + 2 * Real.log 2) / (R' - C')⌉₊ : ℝ) + 1 ≤ n := by
      exact_mod_cast le_max_right N _
    linarith
  rw [div_lt_iff₀ (by linarith)] at hn'
  exact final_arith K (Real.log K) n ε R' C' _ hK1 hlogK0 hPsum hmain hlogK h12 hR0 hRC hC0
    (Nat.cast_nonneg n) hn'

/-- Exchanging the roles of the two users. -/
lemma ach_swap (a b P₁ P₂ R₁ R₂ : ℝ) (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) :
    InGaussianICAchievable b a P₂ P₁ R₂ R₁ := by
  obtain ⟨hR₁, hR₂, hach⟩ := h
  refine ⟨hR₂, hR₁, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hach ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h' := hN n hn
  dsimp only at h' ⊢
  obtain ⟨enc₁, enc₂, dec₁, dec₂, hd₁, hd₂, hp₁, hp₂, havg⟩ := h'
  refine ⟨enc₂, enc₁, dec₂, dec₁, hd₂, hd₁, hp₂, hp₁, ?_⟩
  have hpdf : Measurable (fun z : Fin n → ℝ => ∏ i : Fin n, gaussianPdf1D 1 (z i)) := by
    simp_rw [prod_pdf_eq_phi]; exact continuous_phi.measurable
  have key : ∀ (m₁ : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))))
      (m₂ : Fin (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))))),
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        (if dec₂ (fun i => enc₂ m₁ i + b * enc₁ m₂ i + z₁ i) ≠ m₁ ∨
            dec₁ (fun i => a * enc₂ m₁ i + enc₁ m₂ i + z₂ i) ≠ m₂
          then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
            ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0)) =
      ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        (if dec₁ (fun i => enc₁ m₂ i + a * enc₂ m₁ i + z₁ i) ≠ m₂ ∨
            dec₂ (fun i => b * enc₁ m₂ i + enc₂ m₁ i + z₂ i) ≠ m₁
          then ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (z₁ i)) *
            ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)) else 0) := by
    intro m₁ m₂
    rw [lintegral_lintegral_swap]
    · congr 1; funext z₁; congr 1; funext z₂
      have e1 : (fun i => enc₂ m₁ i + b * enc₁ m₂ i + z₂ i) = fun i => b * enc₁ m₂ i + enc₂ m₁ i + z₂ i := by
        funext i; ring
      have e2 : (fun i => a * enc₂ m₁ i + enc₁ m₂ i + z₁ i) = fun i => enc₁ m₂ i + a * enc₂ m₁ i + z₁ i := by
        funext i; ring
      rw [e1, e2, mul_comm (∏ i : Fin n, gaussianPdf1D 1 (z₂ i))]; simp only [or_comm]
    · apply Measurable.aemeasurable
      refine Measurable.ite ?_ ((hpdf.comp measurable_fst).mul (hpdf.comp measurable_snd)).ennreal_ofReal
        measurable_const
      refine MeasurableSet.union ?_ ?_
      · exact ((hd₂.comp (by fun_prop)) (measurableSet_singleton m₁)).compl
      · exact ((hd₁.comp (by fun_prop)) (measurableSet_singleton m₂)).compl
  simp_rw [key]
  rw [Finset.sum_comm, Nat.mul_comm]
  exact havg

/-- **Sum-rate converse at receiver 2** for `1 ≤ b`. -/
theorem ic_sum_rx2 (a b P₁ P₂ R₁ R₂ : ℝ) (hb : 1 ≤ b) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (h : InGaussianICAchievable a b P₁ P₂ R₁ R₂) : R₁ + R₂ ≤ log2 (1 + b ^ 2 * P₁ + P₂) / 2 := by
  have := ic_sum_rx1 b a P₂ P₁ R₂ R₁ hb hP₂ hP₁ (ach_swap a b P₁ P₂ R₁ R₂ h)
  rw [show 1 + b ^ 2 * P₁ + P₂ = 1 + P₂ + b ^ 2 * P₁ by ring]; linarith

theorem strong_full : ∀ (a b P₁ P₂ : ℝ), 1 ≤ a → 1 ≤ b → 0 < P₁ → 0 < P₂ →
    ∀ r : ℝ × ℝ, InGaussianICAchievable a b P₁ P₂ r.1 r.2 →
    ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ δ > 0, ∃ s : ℝ × ℝ,
      InGaussianHKRegion a b P₁ P₂ s.1 s.2 ∧
      μ₁ * r.1 + μ₂ * r.2 ≤ μ₁ * s.1 + μ₂ * s.2 + δ := by
  intro a b P₁ P₂ ha hb hP₁ hP₂ r hr μ₁ μ₂ hμ₁ hμ₂ δ hδ
  have h1 := ic_R1_le a b P₁ P₂ r.1 r.2 hP₁.le hr
  have h2 := ic_R2_le a b P₁ P₂ r.1 r.2 hP₂.le hr
  have h3 := ic_sum_rx1 a b P₁ P₂ r.1 r.2 ha hP₁.le hP₂.le hr
  have h4 := ic_sum_rx2 a b P₁ P₂ r.1 r.2 hb hP₁.le hP₂.le hr
  have hr1 : 0 ≤ r.1 := hr.1
  have hr2 : 0 ≤ r.2 := hr.2.1
  have hb2 : P₁ ≤ b ^ 2 * P₁ := le_mul_of_one_le_left hP₁.le (by nlinarith)
  have ha2 : P₂ ≤ a ^ 2 * P₂ := le_mul_of_one_le_left hP₂.le (by nlinarith)
  have hc1 : log2 (1 + P₁) ≤ log2 (1 + b ^ 2 * P₁) :=
    log2_mono (by linarith) (by linarith)
  have hc2 : log2 (1 + P₂) ≤ log2 (1 + a ^ 2 * P₂) :=
    log2_mono (by linarith) (by linarith)
  refine ⟨r, ⟨hr1, hr2, 1, fun _ => 1, fun _ => P₁, fun _ => 0, fun _ => P₂, fun _ => 0,
    fun _ => le_rfl.trans' zero_le_one, by simp,
    fun _ => ⟨hP₁.le, le_rfl, hP₂.le, le_rfl⟩, by simp, by simp, ?_⟩, by linarith⟩
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, mul_zero, add_zero, div_one,
    zero_div, zero_add]
  have hz : log2 1 = 0 := by simp [log2]
  rw [hz]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have : 1 + (P₁ + a ^ 2 * P₂) = 1 + P₁ + a ^ 2 * P₂ := by ring
    rw [this]; linarith
  · have : 1 + (P₂ + b ^ 2 * P₁) = 1 + b ^ 2 * P₁ + P₂ := by ring
    rw [this]; linarith
  · linarith
  · have : 1 + (P₁ + a ^ 2 * P₂) = 1 + P₁ + a ^ 2 * P₂ := by ring
    rw [this]; linarith
  · have : 1 + (P₂ + b ^ 2 * P₁) = 1 + b ^ 2 * P₁ + P₂ := by ring
    rw [this]; linarith

end

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R1.H2 := by
  intro hMixed hWeak a b P₁ P₂ ha hb hP₁ hP₂ r hr
  have hr' : InGaussianICAchievable a b P₁ P₂ r.1 r.2 := hr
  obtain ⟨hr1, hr2, -⟩ := hr'
  have hW : ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → ∀ δ > 0, ∃ s : ℝ × ℝ,
      InGaussianHKRegion a b P₁ P₂ s.1 s.2 ∧
      μ₁ * r.1 + μ₂ * r.2 ≤ μ₁ * s.1 + μ₂ * s.2 + δ := by
    rcases lt_or_ge a 1 with ha1 | ha1 <;> rcases lt_or_ge b 1 with hb1 | hb1
    · exact hWeak a b P₁ P₂ ha hb ha1 hb1 hP₁ hP₂ r hr
    · exact hMixed a b P₁ P₂ ha hb (Or.inl ⟨ha1, hb1⟩) hP₁ hP₂ r hr
    · exact hMixed a b P₁ P₂ ha hb (Or.inr ⟨ha1, hb1⟩) hP₁ hP₂ r hr
    · exact strong_full a b P₁ P₂ ha1 hb1 hP₁ hP₂ r hr
  have hK := mem_closure_of_weighted hr1 hr2 hW
  have set_eq := Set.ext (a := { r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2 })
    (b := { r : ℝ × ℝ | _ })
    (OMA.R_itp_gaussian_interference_channel_R1.hk_ten_phases a b P₁ P₂)
  rw [set_eq] at hK
  exact hK

end OMA.R_itp_gaussian_interference_channel_R1_H2_R1
