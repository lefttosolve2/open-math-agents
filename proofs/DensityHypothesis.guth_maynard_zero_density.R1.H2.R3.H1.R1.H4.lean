import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.LSeries.WeylSubconvexity)
-- Credit: @Oceanswave

import Mathlib

section FareyDefsSlice
namespace Real

/-! ### Distance to the nearest integer and guarded reciprocal cap -/

/-- Distance $\|\beta\| = |\beta - \mathrm{round}(\beta)|$ from $\beta \in \mathbb{R}$ to the
nearest integer. -/
noncomputable def distInt (β : ℝ) : ℝ := |β - round β|

/-- Definitional equality for `Real.distInt`. -/
theorem distInt_def (β : ℝ) : distInt β = |β - round β| := by rfl

/-- The nearest-integer distance at $0$ vanishes. -/
@[simp] theorem distInt_zero : distInt 0 = 0 := by simp [distInt]

/-- The nearest-integer distance at $1$ vanishes. -/
@[simp] theorem distInt_one : distInt 1 = 0 := by simp [distInt]

/-- Every integer has nearest-integer distance $0$. -/
@[simp] theorem distInt_intCast (m : ℤ) : distInt m = 0 := by simp [distInt]

/-- Every natural number has nearest-integer distance $0$. -/
@[simp] theorem distInt_natCast (n : ℕ) : distInt n = 0 := by simp [distInt]

/-- The nearest-integer distance is nonnegative. -/
theorem distInt_nonneg (β : ℝ) : 0 ≤ distInt β := abs_nonneg _

/-- Every real number lies within $1/2$ of an integer. -/
theorem distInt_le_half (β : ℝ) : distInt β ≤ 1 / 2 := abs_sub_round β

/-- For every integer $m \in \mathbb{Z}$, $\|\beta\| \le |\beta - m|$. -/
theorem distInt_le_abs_sub_int (β : ℝ) (m : ℤ) : distInt β ≤ |β - m| := round_le β m

/-- For every $\beta \in \mathbb{R}$, some integer $m \in \mathbb{Z}$ attains
$\|\beta\| = |\beta - m|$. -/
theorem exists_int_distInt_eq (β : ℝ) : ∃ m : ℤ, distInt β = |β - m| := ⟨round β, rfl⟩

/-- Evenness $\|-\beta\| = \|\beta\|$ of the nearest-integer distance. -/
@[simp]
theorem distInt_neg (β : ℝ) : distInt (-β) = distInt β := by
  have hle : ∀ x : ℝ, distInt (-x) ≤ distInt x := fun x ↦ by
    calc distInt (-x) ≤ |-x - (-round x : ℤ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  exact le_antisymm (hle β) (by simpa using hle (-β))

/-- Integer-translation invariance $\|\beta + m\| = \|\beta\|$ of `Real.distInt`. -/
@[simp]
theorem distInt_add_intCast (β : ℝ) (m : ℤ) : distInt (β + m) = distInt β := by
  simp [distInt, round_add_intCast, add_sub_add_right_eq_sub]

/-- Integer-subtraction invariance $\|\beta - m\| = \|\beta\|$ of `Real.distInt`. -/
@[simp]
theorem distInt_sub_intCast (β : ℝ) (m : ℤ) : distInt (β - m) = distInt β := by
  simp [distInt, round_sub_intCast, sub_sub_sub_cancel_right]

/-- Periodicity of `Real.distInt` with period $1$. -/
theorem distInt_add_one (β : ℝ) : distInt (β + 1) = distInt β := by
  simpa using distInt_add_intCast β 1

/-- Unit-shift invariance $\|\beta - 1\| = \|\beta\|$. -/
theorem distInt_sub_one (β : ℝ) : distInt (β - 1) = distInt β := by
  simpa using distInt_sub_intCast β 1

/-- Symmetry $\|\alpha - \beta\| = \|\beta - \alpha\|$. -/
theorem distInt_sub_comm (α β : ℝ) : distInt (α - β) = distInt (β - α) := by
  rw [← distInt_neg, neg_sub]

/-- Subadditivity $\|\alpha + \beta\| \le \|\alpha\| + \|\beta\|$ of the nearest-integer
distance. -/
theorem distInt_add_le (α β : ℝ) : distInt (α + β) ≤ distInt α + distInt β := by
  calc distInt (α + β)
      ≤ |α + β - ((round α + round β : ℤ) : ℝ)| := distInt_le_abs_sub_int (α + β) _
    _ = |(α - round α) + (β - round β)| := by push_cast; ring_nf
    _ ≤ |α - round α| + |β - round β| := abs_add_le _ _
    _ = distInt α + distInt β := rfl

/-- Triangle inequality $\|\alpha - \gamma\| \le \|\alpha - \beta\| + \|\beta - \gamma\|$. -/
theorem distInt_sub_le (α β γ : ℝ) : distInt (α - γ) ≤ distInt (α - β) + distInt (β - γ) := by
  rw [show α - γ = (α - β) + (β - γ) by ring]
  exact distInt_add_le (α - β) (β - γ)

/-- Characterization of vanishing nearest-integer distance: $\|\beta\| = 0$ if and only if
$\beta$ is an integer. -/
theorem distInt_eq_zero_iff {β : ℝ} : distInt β = 0 ↔ ∃ m : ℤ, β = m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ distInt_intCast m⟩
  rw [distInt_def, abs_eq_zero, sub_eq_zero] at h
  exact ⟨round β, h⟩

end Real

namespace CircleMethod

/-! ### Standard additive character and trigonometric polynomials -/

/-- The standard $1$-periodic additive character $e(\alpha) = \exp(2\pi i \alpha)$ on
$\mathbb{R}$. -/
noncomputable def stdExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)

/-- Definitional equality for `CircleMethod.stdExp`. -/
theorem stdExp_def (α : ℝ) : stdExp α = Complex.exp (2 * Real.pi * Complex.I * α) := by rfl

/-- Evaluation $e(0) = 1$ of `CircleMethod.stdExp`. -/
@[simp] theorem stdExp_zero : stdExp 0 = 1 := by simp [stdExp]

/-- Additivity $e(\alpha + \beta) = e(\alpha)\,e(\beta)$. -/
theorem stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_add]; push_cast; ring_nf

/-- Subtraction law $e(\alpha - \beta) = e(\alpha) / e(\beta)$. -/
theorem stdExp_sub (α β : ℝ) : stdExp (α - β) = stdExp α / stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_sub]; push_cast; ring_nf

/-- Inversion law $e(-\alpha) = e(\alpha)^{-1}$. -/
theorem stdExp_neg (α : ℝ) : stdExp (-α) = (stdExp α)⁻¹ := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_neg]; push_cast; ring_nf

/-- Complex conjugation $\overline{e(\alpha)} = e(-\alpha)$. -/
theorem star_stdExp (α : ℝ) : star (stdExp α) = stdExp (-α) := by
  rw [stdExp_def, stdExp_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- Unit modulus $|e(\alpha)| = 1$ of the standard additive character. -/
@[simp]
theorem norm_stdExp (α : ℝ) : ‖stdExp α‖ = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * α : ℂ) =
    ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The standard additive character $e(\alpha)$ is everywhere nonzero. -/
@[simp] theorem stdExp_ne_zero (α : ℝ) : stdExp α ≠ 0 := Complex.exp_ne_zero _

/-- At every integer $m \in \mathbb{Z}$, $e(m) = 1$. -/
@[simp]
theorem stdExp_intCast (m : ℤ) : stdExp m = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) =
    m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- At every natural number $n \in \mathbb{N}$, $e(n) = 1$. -/
@[simp] theorem stdExp_natCast (n : ℕ) : stdExp n = 1 := by exact_mod_cast stdExp_intCast n

/-- Evaluation $e(1) = 1$ of `CircleMethod.stdExp`. -/
@[simp] theorem stdExp_one : stdExp 1 = 1 := by simpa using stdExp_natCast 1

/-- Integer-translation invariance $e(\alpha + m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp]
theorem stdExp_add_intCast (α : ℝ) (m : ℤ) : stdExp (α + m) = stdExp α := by
  rw [stdExp_add, stdExp_intCast, mul_one]

/-- Integer-subtraction invariance $e(\alpha - m) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp]
theorem stdExp_sub_intCast (α : ℝ) (m : ℤ) : stdExp (α - m) = stdExp α := by
  rw [stdExp_sub, stdExp_intCast, div_one]

/-- Unit-shift invariance $e(\alpha + 1) = e(\alpha)$ of `CircleMethod.stdExp`. -/
@[simp]
theorem stdExp_add_one (α : ℝ) : stdExp (α + 1) = stdExp α := by
  simpa using stdExp_add_intCast α 1

/-- The standard additive character $e(\alpha)$ is $1$-periodic. -/
theorem stdExp_periodic : Function.Periodic stdExp 1 := stdExp_add_one

/-- Natural-number multiple law $e(n\alpha) = e(\alpha)^n$. -/
theorem stdExp_nat_mul (n : ℕ) (α : ℝ) : stdExp (n * α) = stdExp α ^ n := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- Integer multiple law $e(m\alpha) = e(\alpha)^m$. -/
theorem stdExp_int_mul (m : ℤ) (α : ℝ) : stdExp (m * α) = stdExp α ^ m := by
  rw [stdExp_def, stdExp_def, ← Complex.exp_int_mul]; push_cast; ring_nf

end CircleMethod
end FareyDefsSlice

section FareyBasicSlice
namespace CircleMethod
/-! ### Linear geometric and logarithmic exponential sum bounds -/

/-- Lower bound $|e(\beta) - 1| \ge 4\|\beta\|$ by concavity of $\sin(\pi t)$ on $[0, 1/2]$. -/
theorem four_mul_distInt_le_norm_stdExp_sub_one (β : ℝ) :
    4 * Real.distInt β ≤ ‖stdExp β - 1‖ := by
  set δ : ℝ := β - round β
  have hdist : Real.distInt β = |δ| := Real.distInt_def β
  have hδ_half : |δ| ≤ 1 / 2 := hdist ▸ Real.distInt_le_half β
  have hexp : stdExp β = Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) := by
    rw [← stdExp_sub_intCast β (round β), stdExp_def]
    dsimp [δ]
    push_cast
    ring_nf
  rw [hdist, hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * δ) / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |δ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have h1 : 0 ≤ Real.sin (Real.pi * δ) := by rwa [abs_of_nonneg hδ0] at hsin_nonneg
      rw [abs_of_nonneg hδ0, abs_of_nonneg h1]
    · have h1 : 0 ≤ Real.sin (Real.pi * (-δ)) := by rwa [abs_of_neg hδ0] at hsin_nonneg
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [abs_of_neg hδ0, hneg, abs_neg, abs_of_nonneg h1]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| by field_simp [Real.pi_ne_zero]] at hmul
  linarith

end CircleMethod
end FareyBasicSlice

section VanDerCorputSlice
namespace CircleMethod

/-! ### Weyl--van der Corput inequality -/

private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * star (∑ i ∈ s, f i)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, star_sum, Finset.sum_mul]; simp only [Finset.mul_sum, Complex.re_sum]

private lemma sum_Ioc_shift_eq {a : ℤ} {M H r : ℕ} {f : ℤ → ℂ} (hr : r < H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → f m = 0) :
    ∑ n ∈ Finset.Ioc a (a + (M + H : ℕ)), f (n - r) = ∑ m ∈ Finset.Ioc a (a + M), f m := by
  have hsub : (Finset.Ioc a (a + (M + H : ℕ))).filter (fun n ↦ n - (r : ℤ) ∈ Finset.Ioc a (a + M)) =
      (Finset.Ioc a (a + M)).image (fun m ↦ m + (r : ℤ)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨n - r, ⟨h1, h2⟩, sub_add_cancel n r⟩,
      fun ⟨m, ⟨h1, h2⟩, heq⟩ ↦ ⟨⟨by omega, by omega⟩, by omega, by omega⟩⟩
  rw [← Finset.sum_filter_of_ne (p := fun n ↦ n - (r : ℤ) ∈ Finset.Ioc a (a + M))]
  · rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [add_sub_cancel_right]
  · intro n _ hne; by_contra hnot; exact hne (hsupp (n - r) hnot)

private lemma card_filter_sub_eq (H : ℕ) {h : ℤ} (hh : h ∈ Finset.Ioo (-(H : ℤ)) H) :
    (((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card : ℝ) =
      (H : ℝ) - |(h : ℝ)| := by
  rw [Finset.mem_Ioo] at hh
  set k : ℕ := h.natAbs
  have hcard : ((Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h)).card =
      H - k := by
    by_cases h0 : 0 ≤ h
    · have hk : (k : ℤ) = h := Int.natAbs_of_nonneg h0
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₁ ↦ (r₁, r₁ + k)) := by
        ext ⟨r₁, r₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₁, by omega, rfl, by omega⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).1), Finset.card_range]
    · have hk : (k : ℤ) = -h := by omega
      have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ (p.2 : ℤ) - p.1 = h) =
          (Finset.range (H - k)).image (fun r₂ ↦ (r₂ + k, r₂)) := by
        ext ⟨r₁, r₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨r₂, by omega, by omega, rfl⟩,
          fun ⟨_, _, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ e ↦ (Prod.mk.inj e).2), Finset.card_range]
  rw [hcard, Nat.cast_sub (by omega : k ≤ H)]
  have hkR : (k : ℝ) = |(h : ℝ)| := by
    dsimp [k]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hkR]

/-- Weyl--van der Corput inequality (symmetric form): for any complex sequence $\xi$ supported on
$(a, a + M] \cap \mathbb{Z}$ and any shift parameter $H \ge 1$,
$$\Bigl|\sum_{a < m \le a + M} \xi(m)\Bigr|^2 \le \frac{M + H}{H} \sum_{|h| < H}
\Bigl(1 - \frac{|h|}{H}\Bigr) \mathrm{Re} \sum_{a < m \le a + M} \xi(m)\,\overline{\xi(m - h)}.$$ -/
theorem norm_sum_sq_le_weylVanDerCorput {a : ℤ} {M H : ℕ} {ξ : ℤ → ℂ} (hH : 1 ≤ H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M + H : ℝ) / H) *
        ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  set J : Finset ℤ := Finset.Ioc a (a + (M + H : ℕ))
  have hJ_card : (J.card : ℝ) = (M : ℝ) + H := by
    rw [show J.card = M + H by rw [Int.card_Ioc]; omega, Nat.cast_add]
  have havg : (H : ℂ) * ∑ m ∈ Finset.Ioc a (a + M), ξ m =
      ∑ n ∈ J, ∑ r ∈ Finset.range H, ξ (n - r) := by
    rw [Finset.sum_comm]
    calc (H : ℂ) * ∑ m ∈ Finset.Ioc a (a + M), ξ m
        = ∑ _r ∈ Finset.range H, ∑ m ∈ Finset.Ioc a (a + M), ξ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun _ hr ↦
          (sum_Ioc_shift_eq (Finset.mem_range.mp hr) hsupp).symm
  have hcs : (H : ℝ) ^ 2 * ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M : ℝ) + H) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 := by
    calc (H : ℝ) ^ 2 * ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2
        = ‖∑ n ∈ J, ∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 := by
          rw [← havg, norm_mul, Complex.norm_natCast, mul_pow]
      _ ≤ (∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (J.card : ℝ) * ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [hJ_card]
  let F : ℤ → ℝ := fun h ↦ (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re
  have hexpand : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 =
      (H : ℝ) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, (1 - |(h : ℝ)| / H) * F h := by
    have h1 : ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2 =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H, F ((p.2 : ℤ) - p.1) := by
      calc ∑ n ∈ J, ‖∑ r ∈ Finset.range H, ξ (n - r)‖ ^ 2
          = ∑ n ∈ J, ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              (ξ (n - r₁) * star (ξ (n - r₂))).re :=
            Finset.sum_congr rfl fun n _ ↦ norm_sq_sum_eq_re_double_sum _ _
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H,
              ∑ n ∈ J, (ξ (n - r₁) * star (ξ (n - r₂))).re := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range H, ∑ r₂ ∈ Finset.range H, F ((r₂ : ℤ) - r₁) := by
            refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
            rw [← Complex.re_sum]
            have hsh := sum_Ioc_shift_eq (r := r₁)
              (f := fun m ↦ ξ m * star (ξ (m - ((r₂ : ℤ) - r₁))))
              (Finset.mem_range.mp hr₁) (fun m hm ↦ by rw [hsupp m hm, zero_mul])
            have hprod : ∑ n ∈ J, ξ (n - r₁) * star (ξ (n - r₂)) =
                ∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - ((r₂ : ℤ) - r₁))) :=
              (Finset.sum_congr rfl fun _ _ ↦ by rw [sub_sub_sub_cancel_right]).trans hsh
            rw [hprod]
        _ = _ := by rw [Finset.sum_product]
    have hmaps : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
        ((p.2 : ℤ) - p.1) ∈ Finset.Ioo (-(H : ℤ)) H := fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; rw [Finset.mem_Ioo]; omega
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      nsmul_eq_mul, card_filter_sub_eq H hh, ← mul_assoc,
      show (H : ℝ) * (1 - |(h : ℝ)| / H) = (H : ℝ) - |(h : ℝ)| by field_simp]
  rw [hexpand] at hcs
  exact ((le_div_iff₀' (sq_pos_of_pos hH_pos)).mpr hcs).trans_eq (by dsimp [F]; field_simp)

private lemma sum_Ioc_shift_sub_eq_add {a : ℤ} {M : ℕ} {ξ : ℤ → ℂ} (h : ℤ)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h)) =
      ∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m) := by
  have h1 := (Finset.sum_filter_of_ne (s := Finset.Ioc a (a + M))
    (p := fun m ↦ m - h ∈ Finset.Ioc a (a + M)) (f := fun m ↦ ξ m * star (ξ (m - h))) fun m _ e ↦ by
      by_contra hnot; exact e (by rw [hsupp (m - h) hnot, star_zero, mul_zero])).symm
  have h2 := (Finset.sum_filter_of_ne (s := Finset.Ioc a (a + M))
    (p := fun m ↦ m + h ∈ Finset.Ioc a (a + M)) (f := fun m ↦ ξ (m + h) * star (ξ m)) fun m _ e ↦ by
      by_contra hnot; exact e (by rw [hsupp (m + h) hnot, zero_mul])).symm
  rw [h1, h2]
  refine Finset.sum_nbij (fun m ↦ m - h) ?_ (fun _ _ _ _ e ↦ sub_left_inj.mp e) ?_
    (fun _ _ ↦ by rw [sub_add_cancel])
  · intro m hm; rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.2, by simpa [sub_add_cancel] using hm.1⟩
  · intro m' hm'
    rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_filter] at hm'
    exact ⟨m' + h, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm'.2, by simpa using hm'.1⟩),
      add_sub_cancel_right m' h⟩

/-- Weyl--van der Corput inequality (folded real-part form): separating the diagonal $h = 0$ and
pairing $\pm h$ for $1 \le h < H$ gives
$$\Bigl|\sum_{a < m \le a + M} \xi(m)\Bigr|^2 \le \frac{M + H}{H} \sum_{a < m \le a + M} |\xi(m)|^2
+ \frac{2(M + H)}{H} \sum_{1 \le h < H} \Bigl(1 - \frac{h}{H}\Bigr)
\mathrm{Re} \sum_{a < m \le a + M} \xi(m + h)\,\overline{\xi(m)}.$$ -/
theorem norm_sum_sq_le_weylVanDerCorput_re {a : ℤ} {M H : ℕ} {ξ : ℤ → ℂ} (hH : 1 ≤ H)
    (hsupp : ∀ m, m ∉ Finset.Ioc a (a + M) → ξ m = 0) :
    ‖∑ m ∈ Finset.Ioc a (a + M), ξ m‖ ^ 2 ≤
      ((M + H : ℝ) / H) * ∑ m ∈ Finset.Ioc a (a + M), ‖ξ m‖ ^ 2 +
        (2 * (M + H : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
  refine (norm_sum_sq_le_weylVanDerCorput hH hsupp).trans_eq ?_
  let G : ℤ → ℝ := fun h ↦
    (1 - |(h : ℝ)| / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re
  have hpart : Finset.Ioo (-(H : ℤ)) H =
      insert 0 ((Finset.Ico 1 H).image (fun h : ℕ ↦ (h : ℤ)) ∪
        (Finset.Ico 1 H).image (fun h : ℕ ↦ -(h : ℤ))) := by
    ext z; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, by rintro (rfl | ⟨_, ⟨_, _⟩, rfl⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega⟩
    rcases lt_trichotomy z 0 with _ | rfl | _
    · exact Or.inr (Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩)
  have hsum_eq : ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h =
      G 0 + ∑ h ∈ Finset.Ico 1 H, (G (h : ℤ) + G (-(h : ℤ))) := by
    rw [hpart, Finset.sum_insert (by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
        exact ⟨fun _ ⟨_, _⟩ _ ↦ by omega, fun _ ⟨_, _⟩ _ ↦ by omega⟩),
      Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Ico] at h1 h2
        rcases h1 with ⟨_, ⟨_, _⟩, rfl⟩; rcases h2 with ⟨_, ⟨_, _⟩, _⟩; omega),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ (h : ℤ)) (fun _ _ _ _ e ↦ Int.ofNat.inj e),
      Finset.sum_image (f := G) (g := fun h : ℕ ↦ -(h : ℤ))
        (fun _ _ _ _ e ↦ Int.ofNat.inj (neg_inj.mp e)), ← Finset.sum_add_distrib]
  have hG0 : G 0 = ∑ m ∈ Finset.Ioc a (a + M), ‖ξ m‖ ^ 2 := by
    change (1 - |((0 : ℤ) : ℝ)| / H) *
      (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - 0))).re = _
    simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, one_mul, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hpair : ∀ h : ℕ, G (h : ℤ) + G (-(h : ℤ)) =
      2 * ((1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re) := by
    intro h
    have hpos : (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re =
        (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
      rw [sum_Ioc_shift_sub_eq_add (h : ℤ) hsupp]
    have hneg : (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - -(h : ℤ)))).re =
        (∑ m ∈ Finset.Ioc a (a + M), ξ (m + h) * star (ξ m)).re := by
      simp only [sub_neg_eq_add, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← show star (ξ (m + h) * star (ξ m)) = ξ m * star (ξ (m + h)) by
        rw [star_mul, star_star, mul_comm], Complex.star_def, Complex.conj_re]
    change (1 - |((h : ℤ) : ℝ)| / H) *
        (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - h))).re +
      (1 - |((-(h : ℤ) : ℤ) : ℝ)| / H) *
        (∑ m ∈ Finset.Ioc a (a + M), ξ m * star (ξ (m - -(h : ℤ)))).re = _
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h), hpos, hneg]
    ring
  change ((M + H : ℝ) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, G h = _
  rw [hsum_eq, hG0, Finset.sum_congr rfl (fun h _ ↦ hpair h), ← Finset.mul_sum]; ring

private lemma sum_Ioc_nat_eq_sum_Ioc_int {α : Type*} [AddCommMonoid α] (M₁ M₂ : ℕ) (f : ℕ → α) :
    ∑ m ∈ Finset.Ioc M₁ M₂, f m =
      ∑ z ∈ Finset.Ioc (M₁ : ℤ) ((M₁ : ℤ) + (M₂ - M₁ : ℕ)), f z.toNat := by
  refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) (fun m hm ↦ by rw [Finset.mem_Ioc] at hm ⊢; omega)
    (fun _ _ _ _ e ↦ Int.ofNat.inj e) (fun z hz ↦ ?_) (fun _ _ ↦ by simp)
  rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hz
  exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
    Int.toNat_of_nonneg (by omega)⟩

/-- Weyl--van der Corput inequality on a natural-number interval $(M_1, M_2]$ without any external
support assumption: for any $\xi : \mathbb{N} \to \mathbb{C}$ and $H \ge 1$,
$$\Bigl|\sum_{M_1 < m \le M_2} \xi(m)\Bigr|^2 \le \frac{(M_2 - M_1) + H}{H}
\sum_{M_1 < m \le M_2} |\xi(m)|^2 + \frac{2((M_2 - M_1) + H)}{H} \sum_{1 \le h < H}
\Bigl(1 - \frac{h}{H}\Bigr) \mathrm{Re}
\sum_{M_1 < m \le M_2 - h} \xi(m + h)\,\overline{\xi(m)}.$$ -/
theorem norm_sum_Ioc_nat_sq_le_weylVanDerCorput {M₁ M₂ H : ℕ} {ξ : ℕ → ℂ} (hH : 1 ≤ H) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, ξ m‖ ^ 2 ≤
      (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖ξ m‖ ^ 2 +
        (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) *
          ∑ h ∈ Finset.Ico 1 H,
            (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M₁ (M₂ - h), ξ (m + h) * star (ξ m)).re := by
  let I : Finset ℤ := Finset.Ioc (M₁ : ℤ) ((M₁ : ℤ) + (M₂ - M₁ : ℕ))
  let ξZ : ℤ → ℂ := fun m ↦ if m ∈ I then ξ m.toNat else 0
  have hsum_eq : ∑ m ∈ Finset.Ioc M₁ M₂, ξ m = ∑ m ∈ I, ξZ m :=
    (sum_Ioc_nat_eq_sum_Ioc_int M₁ M₂ ξ).trans (Finset.sum_congr rfl fun _ hz ↦ by simp [ξZ, hz])
  have hnorm_eq : ∑ m ∈ Finset.Ioc M₁ M₂, ‖ξ m‖ ^ 2 = ∑ m ∈ I, ‖ξZ m‖ ^ 2 :=
    (sum_Ioc_nat_eq_sum_Ioc_int M₁ M₂ (‖ξ ·‖ ^ 2)).trans
      (Finset.sum_congr rfl fun _ hz ↦ by simp [ξZ, hz])
  have hshift_eq : ∀ h ∈ Finset.Ico 1 H,
      ∑ m ∈ Finset.Ioc M₁ (M₂ - h), ξ (m + h) * star (ξ m) =
        ∑ m ∈ I, ξZ (m + h) * star (ξZ m) := by
    intro h _
    rw [(Finset.sum_filter_of_ne (s := I) (p := fun m ↦ m + (h : ℤ) ∈ I) fun m _ e ↦ by
      by_contra hnot; exact e (by simp [ξZ, hnot])).symm]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ)
      (fun _ hm ↦ by rw [Finset.mem_Ioc] at hm; simp only [I, Finset.mem_filter, Finset.mem_Ioc]
                     omega)
      (fun _ _ _ _ e ↦ Int.ofNat.inj e) (fun z hz ↦ ?_) (fun m hm ↦ ?_)
    · rw [Set.mem_image]; simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · rw [Finset.mem_Ioc] at hm
      have hm1 : (m : ℤ) ∈ I := by simp only [I, Finset.mem_Ioc]; omega
      have hm2 : (m : ℤ) + (h : ℤ) ∈ I := by simp only [I, Finset.mem_Ioc]; omega
      simp [ξZ, hm1, hm2, show ((m : ℤ) + (h : ℤ)).toNat = m + h by omega]
  rw [hsum_eq, hnorm_eq]
  refine (norm_sum_sq_le_weylVanDerCorput_re (a := (M₁ : ℤ)) (M := M₂ - M₁) (ξ := ξZ) hH
    fun _ hm ↦ by simp only [ξZ, I, hm, ↓reduceIte]).trans_eq ?_
  congr 2; exact Finset.sum_congr rfl fun h hh ↦ by rw [hshift_eq h hh]

end CircleMethod
end VanDerCorputSlice

section WeylExpSumsSlice
open Complex Real Finset
open scoped ComplexConjugate

namespace RiemannZeta

private lemma sum_Icc_mul_sub_succ {a b : ℕ} (hab : a ≤ b) (u z : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) =
      u b * z (b + 1) - u a * z a -
        ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp [mul_sub]
  | succ k hak ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hak, ih]; ring

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

private lemma kusmin_factor_mul_eq_one {θ : ℝ} (hs : Real.sin (θ / 2) ≠ 0) :
    (-((1 / 2 : ℝ) : ℂ) - ((1 / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) * I) *
      (Complex.exp (I * (θ : ℂ)) - 1) = 1 := by
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hexp : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [hexp]; apply Complex.ext
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; linear_combination 2 * Real.sin (θ / 2) * hsc
  · simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, hcos2, hsin2]
    field_simp [hs]; ring

private lemma norm_sum_exp_I_le_of_antitone_diff {a b : ℕ} {g : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hlo : ∀ n ∈ Finset.Icc a b, δ ≤ g (n + 1) - g n)
    (hhi : ∀ n ∈ Finset.Icc a b, g (n + 1) - g n ≤ π)
    (hanti : ∀ n, a ≤ n → n < b → g (n + 1 + 1) - g (n + 1) ≤ g (n + 1) - g n) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (I * (g n : ℂ))‖ ≤ 8 / δ := by
  by_cases hab : a ≤ b
  · let Δ : ℕ → ℝ := fun n ↦ g (n + 1) - g n
    let z : ℕ → ℂ := fun n ↦ Complex.exp (I * (g n : ℂ))
    let cotH : ℕ → ℝ := fun n ↦ Real.cos (Δ n / 2) / Real.sin (Δ n / 2)
    let u : ℕ → ℂ := fun n ↦ -((1 / 2 : ℝ) : ℂ) - ((1 / 2 * cotH n : ℝ) : ℂ) * I
    have hsin_pos : ∀ n ∈ Finset.Icc a b, 0 < Real.sin (Δ n / 2) := fun n hn ↦
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hlo n hn]) (by linarith [hhi n hn, Real.pi_pos])
    have hcos_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ Real.cos (Δ n / 2) := fun n hn ↦
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hlo n hn, Real.pi_pos], by linarith [hhi n hn]⟩
    have hcot_le : ∀ n ∈ Finset.Icc a b, cotH n ≤ π / δ := fun n hn ↦ by
      have h1 : 2 / π * (Δ n / 2) ≤ Real.sin (Δ n / 2) :=
        Real.mul_le_sin (by linarith [hlo n hn]) (by linarith [hhi n hn])
      have h2 : δ / π ≤ Real.sin (Δ n / 2) := by
        have : 2 / π * (Δ n / 2) = Δ n / π := by field_simp [Real.pi_ne_zero]
        have h3 : δ / π ≤ Δ n / π := div_le_div_of_nonneg_right (hlo n hn) Real.pi_pos.le
        linarith
      calc cotH n ≤ 1 / Real.sin (Δ n / 2) :=
            div_le_div_of_nonneg_right (Real.cos_le_one _) (hsin_pos n hn).le
        _ ≤ 1 / (δ / π) := one_div_le_one_div_of_le (div_pos hδ Real.pi_pos) h2
        _ = π / δ := one_div_div δ π
    have hcot_nn : ∀ n ∈ Finset.Icc a b, 0 ≤ cotH n := fun n hn ↦
      div_nonneg (hcos_nn n hn) (hsin_pos n hn).le
    have hid : ∀ n ∈ Finset.Icc a b, u n * (z (n + 1) - z n) = z n := fun n hn ↦ by
      have hfac : z (n + 1) - z n = (Complex.exp (I * (Δ n : ℂ)) - 1) * z n := by
        dsimp only [z, Δ]; rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2
        push_cast; ring
      rw [hfac, ← mul_assoc, kusmin_factor_mul_eq_one (hsin_pos n hn).ne', one_mul]
    have hsum_eq : ∑ n ∈ Finset.Icc a b, z n =
        u b * z (b + 1) - u a * z a - ∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1) := by
      rw [← Finset.sum_congr rfl hid, sum_Icc_mul_sub_succ hab]
    have hnorm_z : ∀ m, ‖z m‖ = 1 := fun m ↦ by
      simp only [z, mul_comm I, Complex.norm_exp_ofReal_mul_I]
    have hnorm_u : ∀ n ∈ Finset.Icc a b, ‖u n‖ ≤ 1 / 2 + π / (2 * δ) := fun n hn ↦ by
      have h1 : ‖u n‖ ≤
          ‖-((1 / 2 : ℝ) : ℂ)‖ + ‖((1 / 2 * cotH n : ℝ) : ℂ) * I‖ := norm_sub_le _ _
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_nonneg (mul_nonneg (by norm_num) (hcot_nn n hn))] at h1
      have h3 : 1 / 2 * cotH n ≤ π / (2 * δ) :=
        (mul_le_mul_of_nonneg_left (hcot_le n hn) (by norm_num)).trans_eq (by ring)
      linarith
    have hcot_mono : ∀ n ∈ Finset.Ico a b, cotH n ≤ cotH (n + 1) := fun n hn ↦ by
      rcases Finset.mem_Ico.mp hn with ⟨han, hnb⟩
      have hnI : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨han, hnb.le⟩
      have hn1I : n + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, hnb⟩
      have hd : Δ (n + 1) / 2 ≤ Δ n / 2 := by linarith [hanti n han hnb]
      have hs : Real.sin (Δ (n + 1) / 2) ≤ Real.sin (Δ n / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hlo (n + 1) hn1I, Real.pi_pos]) (by linarith [hhi n hnI]) hd
      have hc : Real.cos (Δ n / 2) ≤ Real.cos (Δ (n + 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hlo (n + 1) hn1I])
          (by linarith [hhi n hnI, Real.pi_pos]) hd
      exact (div_le_div_of_nonneg_right hc (hsin_pos n hnI).le).trans
        (div_le_div_of_nonneg_left (hcos_nn (n + 1) hn1I) (hsin_pos (n + 1) hn1I) hs)
    have hdiff_sum :
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ ≤ π / (2 * δ) := by
      calc _ ≤ ∑ n ∈ Finset.Ico a b, ‖(u (n + 1) - u n) * z (n + 1)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a b, (1 / 2 * cotH (n + 1) - 1 / 2 * cotH n) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [norm_mul, hnorm_z, mul_one]
            have hsub : u (n + 1) - u n =
                -(((1 / 2 * cotH (n + 1) - 1 / 2 * cotH n : ℝ) : ℂ) * I) := by
              simp only [u]; push_cast; ring
            rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one, abs_of_nonneg (by linarith [hcot_mono n hn])]
        _ = 1 / 2 * cotH b - 1 / 2 * cotH a := sum_Ico_sub_succ hab (fun n ↦ 1 / 2 * cotH n)
        _ ≤ 1 / 2 * (π / δ) := by
            linarith [hcot_le b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩),
              hcot_nn a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
        _ = π / (2 * δ) := by ring
    have h1_le : 1 ≤ π / δ := (one_le_div hδ).mpr
      ((hlo a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)).trans
        (hhi a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)))
    have htri : ‖∑ n ∈ Finset.Icc a b, z n‖ ≤ ‖u b‖ + ‖u a‖ +
        ‖∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1)‖ := by
      rw [hsum_eq]
      have h1 := norm_sub_le (u b * z (b + 1) - u a * z a)
        (∑ n ∈ Finset.Ico a b, (u (n + 1) - u n) * z (n + 1))
      have h2 := norm_sub_le (u b * z (b + 1)) (u a * z a)
      rw [norm_mul, norm_mul, hnorm_z, hnorm_z, mul_one, mul_one] at h2
      linarith
    have hb := hnorm_u b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have ha := hnorm_u a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hcomb : 1 + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) ≤ 5 * π / (2 * δ) := by
      have : π / δ + π / (2 * δ) + π / (2 * δ) + π / (2 * δ) = 5 * π / (2 * δ) := by ring
      linarith
    have hpi : 5 * π / (2 * δ) ≤ 8 / δ := by
      have : 5 * π / 2 ≤ 8 := by linarith [Real.pi_lt_d2]
      calc 5 * π / (2 * δ) = (5 * π / 2) / δ := by ring
        _ ≤ 8 / δ := div_le_div_of_nonneg_right this hδ.le
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero]; positivity

private lemma cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(I * (t : ℂ))) = Complex.exp (-(I * ((t * Real.log n : ℝ) : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

private lemma norm_sum_cpow_neg_I_eq_pos {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, (n : ℂ) ^ (-(I * (t : ℂ)))‖ =
      ‖∑ n ∈ S, Complex.exp (I * ((t * Real.log n : ℝ) : ℂ))‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [cpow_neg_I_mul_eq_exp (hS n hn), ← Complex.exp_conj]
  congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Kusmin–Landau exponential sum bound for `∑_{N < n ≤ M} n^{-it}` when `t ≤ N` and
`M ≤ 2 N`. -/
theorem norm_sum_cpow_neg_I_le_large {N M : ℕ} {t : ℝ} (ht : 1 ≤ t) (hNt : t ≤ N)
    (hMN : M ≤ 2 * N) :
    ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      24 * (N : ℝ) / t := by
  have hNpos : (0 : ℝ) < N := by linarith
  rw [norm_sum_cpow_neg_I_eq_pos (fun n hn ↦ by have := (Finset.mem_Icc.mp hn).1; omega)]
  have hdiff_eq : ∀ n : ℕ, 1 ≤ n →
      t * Real.log (n + 1 : ℕ) - t * Real.log n = t * Real.log (1 + 1 / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_sub, ← Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hn_pos.ne']
    congr 2; push_cast; field_simp
  have hkl := norm_sum_exp_I_le_of_antitone_diff (a := N + 1) (b := M)
    (g := fun n ↦ t * Real.log n) (δ := t / (3 * (N : ℝ))) (by positivity) ?_ ?_ ?_
  · exact hkl.trans_eq (by field_simp; ring)
  · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq n (by omega)]
    have hlog : 1 / ((n : ℝ) + 1) ≤ Real.log (1 + 1 / (n : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))
      refine (le_of_eq ?_).trans h1; field_simp; ring
    have hM3 : (n : ℝ) + 1 ≤ 3 * (N : ℝ) := by
      have : (n : ℝ) ≤ 2 * N := by exact_mod_cast hnM.trans hMN
      linarith
    calc t / (3 * (N : ℝ)) ≤ t / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hM3
      _ = t * (1 / ((n : ℝ) + 1)) := by ring
      _ ≤ t * Real.log (1 + 1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
  · intro n hn; have hn1 : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq n (by omega)]
    have hlog : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))]
    have htn : t * (1 / (n : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hn_pos]
      exact hNt.trans (by exact_mod_cast (by omega : N ≤ n))
    calc t * Real.log (1 + 1 / (n : ℝ)) ≤ t * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 1 := htn
      _ ≤ π := by linarith [Real.pi_gt_three]
  · intro n han _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hdiff_eq (n + 1) (by omega), hdiff_eq n (by omega)]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    gcongr; linarith

end RiemannZeta
end WeylExpSumsSlice

section EulerMaclaurinZetaSlice
open Complex Real Filter Topology MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-- Scaled 5th Bernoulli polynomial $P_5(u) = B_5(u) / 120$ on $[0, 1]$. -/
noncomputable def emPoly5 (u : ℝ) : ℝ :=
  (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) / 120

/-- Explicit formula for `emPoly5`. -/
theorem emPoly5_def (u : ℝ) :
    emPoly5 u =
      (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) / 120 := rfl

@[simp]
theorem emPoly5_zero : emPoly5 0 = 0 := by
  rw [emPoly5_def]
  norm_num

@[simp]
theorem emPoly5_one : emPoly5 1 = 0 := by
  rw [emPoly5_def]
  norm_num

/-- Sharp elementary bound $|P_5(u)| \le 1 / 4000$ for $u \in [0, 1]$. -/
theorem abs_emPoly5_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |emPoly5 u| ≤ 1 / 4000 := by
  set v : ℝ := (u - 1 / 2) ^ 2
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 / 4 := by
    have : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (u - 1 / 2)]
    exact hsq
  have hB5 : (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) ^ 2 =
      v * (1 / 4 - v) ^ 2 * (7 / 12 - v) ^ 2 := by
    dsimp [v]
    ring
  have hv_cubic : v * (1 / 4 - v) ^ 2 ≤ 1 / 432 := by
    have hident : 1 / 432 - v * (1 / 4 - v) ^ 2 = (v - 1 / 12) ^ 2 * (1 / 3 - v) := by ring
    have hpos : 0 ≤ (v - 1 / 12) ^ 2 * (1 / 3 - v) := by
      exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hfac : (7 / 12 - v) ^ 2 ≤ (7 / 12) ^ 2 := by nlinarith
  have hB5_sq : (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) ^ 2 ≤
      (1 / 432) * (7 / 12) ^ 2 := by
    rw [hB5]
    exact mul_le_mul hv_cubic hfac (sq_nonneg _) (by norm_num)
  have hem_sq : (emPoly5 u) ^ 2 ≤ (1 / 4000 : ℝ) ^ 2 := by
    rw [emPoly5_def, div_pow]
    nlinarith [hB5_sq]
  rw [← sq_abs] at hem_sq
  nlinarith [abs_nonneg (emPoly5 u)]

/-- Main (finite-sum plus boundary) part of the order-3 Euler–Maclaurin formula for
`riemannZeta`. -/
noncomputable def zetaEM3 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
    (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1) -
    (s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)

/-- Explicit formula for `zetaEM3`. -/
theorem zetaEM3_def (N : ℕ) (s : ℂ) :
    zetaEM3 N s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1) -
        (s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3) := rfl

/-- Remainder series in the order-3 Euler–Maclaurin formula for `riemannZeta`. -/
noncomputable def zetaEM3Rem (N : ℕ) (s : ℂ) : ℂ :=
  -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
    ∑' m : ℕ, ∫ u in (0 : ℝ)..1,
      (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)

/-- Explicit formula for `zetaEM3Rem`. -/
theorem zetaEM3Rem_def (N : ℕ) (s : ℂ) :
    zetaEM3Rem N s =
      -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
        ∑' m : ℕ, ∫ u in (0 : ℝ)..1,
          (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := rfl

private lemma hasDerivAt_ofReal_add_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ w)
      (w * ((a + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : 0 < a + u := by linarith
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * ((a + u : ℝ) : ℂ) ^ (w - 1))
      ((a + u : ℝ) : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id ((a + u : ℝ) : ℂ)).cpow_const
      (Or.inl (by simpa using hpos))
  have h2 : HasDerivAt (fun x : ℝ ↦ a + x) 1 u := (hasDerivAt_id u).const_add a
  have h3 := HasDerivAt.scomp u h1.comp_ofReal h2
  simpa [Function.comp_def, one_smul] using h3

private lemma cpow_step_identity (m : ℕ) (hm : 1 ≤ m) (s : ℂ) :
    (∫ u in (0 : ℝ)..1, (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) -
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
        (∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5)) =
      (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ (-s) + (m : ℂ) ^ (-s)) +
        (s / 12) * (((m + 1 : ℕ) : ℂ) ^ (-s - 1) - (m : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) * (((m + 1 : ℕ) : ℂ) ^ (-s - 3) - (m : ℂ) ^ (-s - 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let p1 : ℝ → ℂ := fun u ↦ ((u - 1 / 2 : ℝ) : ℂ)
  let p2 : ℝ → ℂ := fun u ↦ (((u ^ 2 - u + 1 / 6) / 2 : ℝ) : ℂ)
  let p3 : ℝ → ℂ := fun u ↦ (((u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6 : ℝ) : ℂ)
  let p4 : ℝ → ℂ := fun u ↦ (((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24 : ℝ) : ℂ)
  let p5 : ℝ → ℂ := fun u ↦ (emPoly5 u : ℂ)
  let g0 : ℝ → ℂ := fun u ↦ (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)
  let g1 : ℝ → ℂ := fun u ↦ -s * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)
  let g2 : ℝ → ℂ := fun u ↦ s * (s + 1) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)
  let g3 : ℝ → ℂ := fun u ↦ -(s * (s + 1) * (s + 2)) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 3)
  let g4 : ℝ → ℂ := fun u ↦
    s * (s + 1) * (s + 2) * (s + 3) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)
  let g5 : ℝ → ℂ := fun u ↦
    -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5)
  let F : ℝ → ℂ := fun u ↦
    p1 u * g0 u - p2 u * g1 u + p3 u * g2 u - p4 u * g3 u + p5 u * g4 u
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (g0 u + p5 u * g5 u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hp1 : HasDerivAt p1 1 u := by
      have h : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      simpa [p1] using h.ofReal_comp
    have hp2 : HasDerivAt p2 (p1 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - x + 1 / 6) / 2) (u - 1 / 2) u := by
        have h0 := (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2
        refine h0.congr_deriv ?_; ring
      simpa [p2, p1] using h.ofReal_comp
    have hp3 : HasDerivAt p3 (p2 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x) / 6)
          ((u ^ 2 - u + 1 / 6) / 2) u := by
        have h0 := (((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
          ((hasDerivAt_id u).const_mul (1 / 2 : ℝ))).div_const 6
        refine h0.congr_deriv ?_; ring
      simpa [p3, p2] using h.ofReal_comp
    have hp4 : HasDerivAt p4 (p3 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) / 24)
          ((u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6) u := by
        have h0 := ((((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul 2)).add
          (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ)).div_const 24
        refine h0.congr_deriv ?_; ring
      simpa [p4, p3] using h.ofReal_comp
    have hp5 : HasDerivAt p5 (p4 u) u := by
      have h : HasDerivAt emPoly5 ((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24) u := by
        have h0 := ((((hasDerivAt_pow 5 u).sub ((hasDerivAt_pow 4 u).const_mul (5 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 u).const_mul (5 / 3 : ℝ))).sub
          ((hasDerivAt_id u).const_mul (1 / 6 : ℝ))).div_const 120
        refine h0.congr_deriv ?_; ring
      simpa [p5, p4] using h.ofReal_comp
    have hg0 : HasDerivAt g0 (g1 u) u := by
      simpa [g0, g1] using hasDerivAt_ofReal_add_cpow hm_pos (-s) hu0
    have hg1 : HasDerivAt g1 (g2 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 1) hu0).const_mul (-s)
      refine h.congr_deriv ?_
      simp only [g2]
      have hexp : -s - 1 - 1 = -s - 2 := by ring
      rw [hexp]; ring
    have hg2 : HasDerivAt g2 (g3 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 2) hu0).const_mul (s * (s + 1))
      refine h.congr_deriv ?_
      simp only [g3]
      have hexp : -s - 2 - 1 = -s - 3 := by ring
      rw [hexp]; ring
    have hg3 : HasDerivAt g3 (g4 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 3) hu0).const_mul
        (-(s * (s + 1) * (s + 2)))
      refine h.congr_deriv ?_
      simp only [g4]
      have hexp : -s - 3 - 1 = -s - 4 := by ring
      rw [hexp]; ring
    have hg4 : HasDerivAt g4 (g5 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 4) hu0).const_mul
        (s * (s + 1) * (s + 2) * (s + 3))
      refine h.congr_deriv ?_
      simp only [g5]
      have hexp : -s - 4 - 1 = -s - 5 := by ring
      rw [hexp]; ring
    have hsum := ((((hp1.mul hg0).sub (hp2.mul hg1)).add (hp3.mul hg2)).sub (hp4.mul hg3)).add
      (hp5.mul hg4)
    refine hsum.congr_deriv ?_
    ring
  have hcont_g0 : ContinuousOn g0 (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_ofReal_add_cpow hm_pos (-s) hu.1).continuousAt.continuousWithinAt
  have hcont_rem : ContinuousOn (fun u ↦ p5 u * g5 u) (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hp5c : ContinuousAt p5 u := by
      change ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u
      exact continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
    have hg5c : ContinuousAt g5 u :=
      ((hasDerivAt_ofReal_add_cpow hm_pos (-s - 5) hu.1).continuousAt).const_mul _
    exact (hp5c.mul hg5c).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_g0.add hcont_rem).intervalIntegrable
  rw [intervalIntegral.integral_add hcont_g0.intervalIntegrable hcont_rem.intervalIntegrable]
    at hftc
  have hrem_pull :
      (∫ u in (0 : ℝ)..1, p5 u * g5 u) =
        -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
          ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; simp only [p5, g5]; ring
  rw [hrem_pull] at hftc
  have hval : F 1 - F 0 =
      (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ (-s) + (m : ℂ) ^ (-s)) +
        (s / 12) * (((m + 1 : ℕ) : ℂ) ^ (-s - 1) - (m : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) *
          (((m + 1 : ℕ) : ℂ) ^ (-s - 3) - (m : ℂ) ^ (-s - 3)) := by
    have hm0 : (((m : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (m : ℂ) := by simp
    have hm1 : (((m : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by simp
    simp only [F, p1, p2, p3, p4, p5, g0, g1, g2, g3, g4, emPoly5_zero, emPoly5_one, hm0, hm1]
    norm_num
    ring
  rw [hval] at hftc
  simpa [g0, sub_eq_add_neg] using hftc

private lemma integral_cpow_unit (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hne : s ≠ 1) :
    (∫ u in (0 : ℝ)..1, (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) =
      (((m : ℂ) ^ (1 - s)) - (((m + 1 : ℕ) : ℂ) ^ (1 - s))) / (s - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (((m : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_ofReal_add_cpow hm_pos (1 - s) hu.1).div_const (1 - s)
    refine h.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ h1s]
    have : 1 - s - 1 = -s := by ring
    rw [this]
  have hcont : ContinuousOn (fun u : ℝ ↦ (((m : ℝ) + u : ℝ) : ℂ) ^ (-s))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_ofReal_add_cpow hm_pos (-s) hu.1).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  have hm0 : (((m : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (m : ℂ) := by simp
  have hm1 : (((m : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by simp
  rw [hm0, hm1]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1s, hs1]
  ring

private lemma norm_em5_term_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re) (m : ℕ) :
    ‖∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
      (1 / 4000 : ℝ) *
        ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
          (s.re + 4)) := by
  have hpos_m : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖(emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
        (1 / 4000 : ℝ) * ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5)) := by
    intro u hu
    have hpu : 0 < ((N + m : ℕ) + u : ℝ) := by linarith [hu.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpu]
    have hre_eq : (-s - 5).re = -(s.re + 5) := by simp; ring
    rw [hre_eq]
    exact mul_le_mul_of_nonneg_right (abs_emPoly5_le hu.1.le hu.2) (Real.rpow_nonneg hpu.le _)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ (1 / 4000 : ℝ) * ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
    have hc : ContinuousAt (fun x : ℝ ↦ ((N + m : ℕ) : ℝ) + x) u :=
      continuousAt_const.add continuousAt_id
    exact ((hc.rpow_const (Or.inl hpu.ne')).const_mul _).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hnorm_u) hint_rhs
  have heval : ∫ u in (0 : ℝ)..1, ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5)) =
      (((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
        (s.re + 4) := by
    have hne : -(s.re + 4) ≠ 0 := by linarith
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (((N + m : ℕ) : ℝ) + x) ^ (-(s.re + 4)) / (-(s.re + 4)))
          ((((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have h0 : HasDerivAt (fun x : ℝ ↦ ((N + m : ℕ) : ℝ) + x) 1 u :=
        (hasDerivAt_id u).const_add _
      have h1 := (h0.rpow_const (p := -(s.re + 4)) (Or.inl hpu.ne')).div_const (-(s.re + 4))
      refine h1.congr_deriv ?_
      rw [one_mul, mul_div_cancel_left₀ _ hne]
      congr 1; ring
    have hcont : ContinuousOn (fun u : ℝ ↦ (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)))
        (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      exact ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hpu.ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1 : ((N + m : ℕ) : ℝ) + 1 = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [add_zero, h1]
    field_simp [hne, show s.re + 4 ≠ 0 by linarith]
    ring
  rw [intervalIntegral.integral_const_mul, heval] at hle
  exact hle

private lemma hasSum_telescope_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦
      ((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))
      ((N : ℝ) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ K : ℕ,
        ∑ m ∈ Finset.range K, (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α)) =
          (N : ℝ) ^ (-α) - ((N + K : ℕ) : ℝ) ^ (-α) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + (K + 1) = N + K + 1 := by omega
        rw [this]; ring
    simp_rw [hsum]
    have htend : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (by simpa [add_comm] using tendsto_add_atTop_nat N)
      exact (tendsto_rpow_neg_atTop hα).comp h1
    simpa using tendsto_const_nhds.sub htend
  · intro m
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))

private lemma riemannZeta_eq_em3_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = zetaEM3 N s + zetaEM3Rem N s := by
  have hne : s ≠ 1 := by
    intro h
    have : s.re = 1 := by rw [h]; simp
    linarith
  have hre0 : 0 < s.re := by linarith
  have hstep_sum : ∀ K : ℕ,
      (∑ n ∈ Finset.Icc 1 (N + K), (n : ℂ) ^ (-s)) =
        zetaEM3 N s -
          (((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
            (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
            (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
            (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
          (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
            ∑ m ∈ Finset.range K,
              ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := by
    intro K
    induction K with
    | zero =>
      simp [zetaEM3_def]
    | succ K ih =>
      have hIcc : Finset.Icc 1 (N + (K + 1)) = insert (N + K + 1) (Finset.Icc 1 (N + K)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : N + K + 1 ∉ Finset.Icc 1 (N + K) := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ]
      have hid := cpow_step_identity (N + K) (by omega) s
      rw [integral_cpow_unit (N + K) (by omega) hne] at hid
      have hcast : (N + (K + 1) : ℕ) = N + K + 1 := by omega
      rw [hcast]
      have hstep_eq :
          (((N + K + 1 : ℕ) : ℂ) ^ (-s)) =
            (((N + K : ℕ) : ℂ) ^ (1 - s) - ((N + K + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) +
            (1 / 2 : ℂ) * (((N + K + 1 : ℕ) : ℂ) ^ (-s) - ((N + K : ℕ) : ℂ) ^ (-s)) -
            (s / 12) * (((N + K + 1 : ℕ) : ℂ) ^ (-s - 1) - ((N + K : ℕ) : ℂ) ^ (-s - 1)) +
            (s * (s + 1) * (s + 2) / 720) *
              (((N + K + 1 : ℕ) : ℂ) ^ (-s - 3) - ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
            (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
              ∫ u in (0 : ℝ)..1,
                (emPoly5 u : ℂ) * (((N + K : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := by
        linear_combination -hid
      linear_combination hstep_eq
  -- Take K → ∞: LHS tends to `riemannZeta s`, boundary terms tend to 0, remainder tends to
  -- `zetaEM3Rem`.
  have hzeta_sum : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) := by
      refine Summable.of_norm ?_
      have hr : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) :=
        Real.summable_one_div_nat_rpow.mpr hs
      refine hr.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
        have hre0' : s.re ≠ 0 := by linarith
        simp [Complex.zero_cpow hs0, Real.zero_rpow hre0']
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [one_div, one_div, norm_inv, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact hsumm.hasSum
  have hlhs_tend : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N + K), (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have hadd : Tendsto (fun K : ℕ ↦ N + K + 1) atTop atTop :=
      (tendsto_add_atTop_nat (N + 1)).congr fun K ↦ by omega
    have hshift : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (N + K + 1), 1 / (n : ℂ) ^ s)
        atTop (𝓝 (riemannZeta s)) :=
      hzeta_sum.tendsto_sum_nat.comp hadd
    refine hshift.congr fun K ↦ ?_
    have h0 : (0 : ℂ) ^ s = 0 :=
      Complex.zero_cpow (by intro h0; rw [h0] at hs; simp at hs; linarith)
    rw [Finset.range_eq_Ico, show N + K + 1 = (N + K) + 1 from rfl]
    have hsplit : Finset.Ico 0 (N + K + 1) = insert 0 (Finset.Icc 1 (N + K)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, h0, div_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [one_div, Complex.cpow_neg]
  have hcpow_zero : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ K : ℕ, ‖((N + K : ℕ) : ℂ) ^ w‖ = ((N + K : ℕ) : ℝ) ^ w.re := by
      intro K
      have hpos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    simp_rw [h1]
    have hneg : 0 < -w.re := by linarith
    have h2 : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (by simpa [add_comm] using tendsto_add_atTop_nat N)
    simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hneg).comp h2
  have hrem_sum : Summable (fun m : ℕ ↦
      ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)) := by
    have hdom : Summable (fun m : ℕ ↦
        (1 / 4000 : ℝ) *
          ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
            (s.re + 4))) := by
      simpa [mul_div_assoc] using
        ((hasSum_telescope_rpow hN (by linarith : 0 < s.re + 4)).summable.div_const
          (s.re + 4)).mul_left (1 / 4000 : ℝ)
    exact Summable.of_norm_bounded hdom fun m ↦ norm_em5_term_le hN hre0 m
  have hrhs_tend : Tendsto (fun K : ℕ ↦
        zetaEM3 N s -
          (((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
            (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
            (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
            (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
          (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
            ∑ m ∈ Finset.range K,
              ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5))
      atTop (𝓝 (zetaEM3 N s + zetaEM3Rem N s)) := by
    have ht1 := (hcpow_zero (1 - s) (by simp; linarith)).div_const (s - 1)
    have ht2 := (hcpow_zero (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ)
    have ht3 := (hcpow_zero (-s - 1) (by simp; linarith)).const_mul (s / 12)
    have ht4 := (hcpow_zero (-s - 3) (by simp; linarith)).const_mul (s * (s + 1) * (s + 2) / 720)
    have hbdry : Tendsto (fun K : ℕ ↦
        ((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
          (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
          (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
          (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) atTop (𝓝 0) := by
      simpa using ((ht1.sub ht2).add ht3).sub ht4
    have hrem := hrem_sum.hasSum.tendsto_sum_nat.const_mul
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4))
    have hcomb := (tendsto_const_nhds (x := zetaEM3 N s) |>.sub hbdry).sub hrem
    simpa [zetaEM3Rem_def, sub_eq_add_neg, neg_mul] using hcomb
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun K ↦ (hstep_sum K).symm)

private lemma differentiableOn_zetaEM3Rem {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (zetaEM3Rem N) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2
  have hr_pos : 0 < r := by positivity
  have hball_re : ∀ s ∈ Metric.ball s₀ r, r < s.re := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt hs
    have h2 := (abs_lt.mp h1).1
    simp only [Complex.sub_re] at h2
    dsimp [r] at h2 ⊢
    linarith
  let g : ℕ → ℂ → ℂ := fun m s ↦
    ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)
  let g' : ℕ → ℂ → ℂ := fun m s ↦
    ∫ u in (0 : ℝ)..1,
      (emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
        (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))
  have hg_deriv : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ r, HasDerivAt (g m) (g' m s) s := by
    intro m s hs
    have hball_nhds : Metric.ball s₀ r ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
    have hpos_m : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let bound : ℝ → ℝ := fun _ ↦
      (1 / 4000 : ℝ) * (((N + m : ℕ) : ℝ) ^ (-(r + 5)) * |Real.log (((N + m : ℕ) : ℝ) + 1)|)
    have hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5))
        (volume.restrict (Set.uIoc 0 1)) := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-z - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-z - 5) hu.1.le).continuousAt
      exact (hp5.mul hcp).continuousWithinAt
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-s - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-s - 5) hu.1).continuousAt
      exact (hp5.mul hcp).continuousWithinAt
    have hmeas' : AEStronglyMeasurable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) *
          ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
            (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ))))
        (volume.restrict (Set.uIoc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-s - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-s - 5) hu.1.le).continuousAt
      have hlg : ContinuousAt (fun x : ℝ ↦ -Complex.log (((N + m : ℕ) + x : ℝ) : ℂ)) u := by
        have hmem : (((N + m : ℕ) + u : ℝ) : ℂ) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hpu))
        have hc : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ)) u :=
          continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
        have hclog : ContinuousAt Complex.log (((N + m : ℕ) + u : ℝ) : ℂ) :=
          (Complex.hasDerivAt_log hmem).continuousAt
        exact (hclog.comp (f := fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ)) hc).neg
      exact (hp5.mul (hcp.mul hlg)).continuousWithinAt
    have hbd : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball s₀ r,
        ‖(emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5) *
          (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))‖ ≤ bound u := by
      refine ae_of_all _ fun u hu z hz ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by
        have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
        linarith [hu.1]
      have hpu_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpu_pos,
        ← Complex.ofReal_log hpu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have hre_z : r < z.re := hball_re z hz
      have hpow_le : (((N + m : ℕ) : ℝ) + u) ^ (-z - 5).re ≤
          ((N + m : ℕ) : ℝ) ^ (-(r + 5)) := by
        have hexp : (-z - 5).re = -(z.re + 5) := by simp; ring
        rw [hexp]
        calc (((N + m : ℕ) : ℝ) + u) ^ (-(z.re + 5))
            ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(r + 5)) :=
              Real.rpow_le_rpow_of_exponent_le hpu (by linarith)
          _ ≤ ((N + m : ℕ) : ℝ) ^ (-(r + 5)) :=
              Real.rpow_le_rpow_of_nonpos hpos_m (by linarith [hu.1]) (by linarith)
      have hlog_le : |Real.log (((N + m : ℕ) : ℝ) + u)| ≤
          |Real.log (((N + m : ℕ) : ℝ) + 1)| := by
        have h0a : 0 ≤ Real.log (((N + m : ℕ) : ℝ) + u) := Real.log_nonneg hpu
        have h0b : 0 ≤ Real.log (((N + m : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith [hu.2])
        rw [abs_of_nonneg h0a, abs_of_nonneg h0b]
        exact Real.log_le_log hpu_pos (by linarith [hu.2])
      exact mul_le_mul (abs_emPoly5_le hu.1.le hu.2)
        (mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg hpos_m.le _))
        (by positivity) (by norm_num)
    have hdiff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball s₀ r,
        HasDerivAt (fun w : ℂ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-w - 5))
          ((emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5) *
            (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))) z := by
      refine ae_of_all _ fun u hu z _ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hne0 : (((N + m : ℕ) + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpu.ne'
      have hexp : HasDerivAt (fun w : ℂ ↦ -w - 5) (-1) z :=
        (hasDerivAt_id z).neg.sub_const 5
      have hcp := HasDerivAt.const_cpow hexp (Or.inl hne0)
      refine (hcp.const_mul (emPoly5 u : ℂ)).congr_deriv ?_
      ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
      hmeas hint hmeas' hbd intervalIntegrable_const hdiff).2
  -- Uniform summable bound for `‖g' m s‖` on `ball s₀ r`:
  let u_bd : ℕ → ℝ := fun m ↦ (1 / 4000 : ℝ) * (((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)))
  have hu_sum : Summable u_bd := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun m : ℕ ↦ (((N + m : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) := by
      simpa [add_comm] using (summable_nat_add_iff N).mpr hp
    refine (hshift.mul_left (1 / 4000 : ℝ)).congr fun m ↦ ?_
    simp [u_bd]
  have hg'_bd : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ r, ‖g' m s‖ ≤ u_bd m := by
    intro m s hs
    have hpos_m : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
    have hnorm_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖(emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
          (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))‖ ≤ u_bd m := by
      intro u hu
      have hpu : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hpu_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpu_pos,
        ← Complex.ofReal_log hpu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have hre_s : r < s.re := hball_re s hs
      have hlog_le : |Real.log (((N + m : ℕ) : ℝ) + u)| ≤ ((N + m : ℕ) : ℝ) + u := by
        rw [abs_of_nonneg (Real.log_nonneg hpu)]
        linarith [Real.log_le_sub_one_of_pos hpu_pos]
      have hpow_le : (((N + m : ℕ) : ℝ) + u) ^ (-s - 5).re *
          |Real.log (((N + m : ℕ) : ℝ) + u)| ≤ ((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
        have hexp : (-s - 5).re = -(s.re + 5) := by simp; ring
        rw [hexp]
        calc (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)) * |Real.log (((N + m : ℕ) : ℝ) + u)|
            ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)) * (((N + m : ℕ) : ℝ) + u) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hpu_pos.le _)
          _ = (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 4)) := by
              rw [← Real.rpow_add hpu_pos]; congr 1; ring
          _ ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hpu (by linarith)
          _ ≤ ((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by norm_num)
      exact mul_le_mul (abs_emPoly5_le hu.1.le hu.2) hpow_le (by positivity) (by norm_num)
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ hnorm_u) (intervalIntegrable_const (μ := volume))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hle
  have hg0 : Summable fun m ↦ g m s₀ := by
    have hdom : Summable (fun m : ℕ ↦
        (1 / 4000 : ℝ) *
          ((((N + m : ℕ) : ℝ) ^ (-(s₀.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s₀.re + 4))) /
            (s₀.re + 4))) := by
      simpa [mul_div_assoc] using
        ((hasSum_telescope_rpow hN (by linarith : 0 < s₀.re + 4)).summable.div_const
          (s₀.re + 4)).mul_left (1 / 4000 : ℝ)
    exact Summable.of_norm_bounded hdom fun m ↦ norm_em5_term_le hN hre0 m
  have htsum_diff : DifferentiableAt ℂ (fun s ↦ ∑' m : ℕ, g m s) s₀ :=
    (hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball s₀ r).isPreconnected hg_deriv hg'_bd
      (Metric.mem_ball_self hr_pos) hg0 (Metric.mem_ball_self hr_pos)).differentiableAt
  have hpoly : DifferentiableAt ℂ
      (fun s : ℂ ↦ -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4))) s₀ := by
    fun_prop
  have hprod : DifferentiableAt ℂ (zetaEM3Rem N) s₀ := by
    have hfun : zetaEM3Rem N =
        fun s ↦ -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * ∑' m : ℕ, g m s := by
      funext s; exact zetaEM3Rem_def N s
    rw [hfun]
    exact hpoly.fun_mul htsum_diff
  exact hprod.differentiableWithinAt

private lemma convex_comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hy
  · have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma convex_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hy
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma isPreconnected_rightHalf_punctured :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let A : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let C : Set ℂ := {s : ℂ | 1 < s.re}
  let D : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hconvA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_gt ha hb hab hx.2 hy.2⟩
  have hconvB : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_lt ha hb hab hx.2 hy.2⟩
  have hconvC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 1 < (a • x + b • y).re
    simpa using convex_comb_gt ha hb hab hx hy
  have hconvD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_lt ha hb hab hx.2 hy.2⟩
  have hCA : IsPreconnected (C ∪ A) :=
    hconvC.isPreconnected.union (2 + I) (by simp [C]) (by simp [A]) hconvA.isPreconnected
  have hCAB : IsPreconnected ((C ∪ A) ∪ B) :=
    hCA.union (2 - I) (Or.inl (by simp [C])) (by simp [B]) hconvB.isPreconnected
  have hCABD : IsPreconnected (((C ∪ A) ∪ B) ∪ D) :=
    hCAB.union (1 / 2 + I) (Or.inl (Or.inr (by simp [A]))) (by simp [D]; norm_num)
      hconvD.isPreconnected
  have heq : (((C ∪ A) ∪ B) ∪ D) = {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    ext s
    change (((1 < s.re ∨ (0 < s.re ∧ 0 < s.im)) ∨ (0 < s.re ∧ s.im < 0)) ∨
      (0 < s.re ∧ s.re < 1)) ↔ (0 < s.re ∧ s ≠ 1)
    constructor
    · rintro (((hC | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by linarith, fun h ↦ by rw [h] at hC; simp at hC⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · rcases lt_trichotomy s.im 0 with him | him0 | him
        · exact Or.inl (Or.inr ⟨hre, him⟩)
        · exfalso; exact hne (Complex.ext (by simpa using heq1) (by simpa using him0))
        · exact Or.inl (Or.inl (Or.inr ⟨hre, him⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← heq]

/-- Order-3 Euler–Maclaurin formula for `riemannZeta s` on the open right half-plane
`0 < s.re`, `s ≠ 1`, for every `N ≥ 1`. -/
theorem riemannZeta_eq_zetaEM3_add_rem {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re)
    (hne : s ≠ 1) :
    riemannZeta s = zetaEM3 N s + zetaEM3Rem N s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_pre : IsPreconnected U := isPreconnected_rightHalf_punctured
  have hana_lhs : AnalyticOnNhd ℂ riemannZeta U := by
    have hdiff : DifferentiableOn ℂ riemannZeta U := fun z hz ↦
      (differentiableAt_riemannZeta hz.2).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hana_rhs : AnalyticOnNhd ℂ (fun z ↦ zetaEM3 N z + zetaEM3Rem N z) U := by
    have hdiff_main : DifferentiableOn ℂ (zetaEM3 N) U := by
      intro z hz
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
        refine DifferentiableAt.fun_sum fun n hn ↦ ?_
        have hn0 : (n : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
        exact ((differentiableAt_id.neg).const_cpow (Or.inl hn0))
      have ht1 : DifferentiableAt ℂ (fun w : ℂ ↦ (N : ℂ) ^ (1 - w) / (w - 1)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hN0) |>.div
          (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2)
      have ht2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (N : ℂ) ^ (-w)) z :=
        (differentiableAt_id.neg.const_cpow (Or.inl hN0)).const_mul _
      have ht3 : DifferentiableAt ℂ (fun w : ℂ ↦ (w / 12) * (N : ℂ) ^ (-w - 1)) z :=
        (differentiableAt_id.div_const 12).mul
          ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hN0))
      have ht4 : DifferentiableAt ℂ
          (fun w : ℂ ↦ (w * (w + 1) * (w + 2) / 720) * (N : ℂ) ^ (-w - 3)) z := by
        have hp : DifferentiableAt ℂ (fun w : ℂ ↦ w * (w + 1) * (w + 2) / 720) z := by fun_prop
        exact hp.mul ((differentiableAt_id.neg.sub_const 3).const_cpow (Or.inl hN0))
      have hfun : zetaEM3 N = fun w : ℂ ↦
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) -
            (1 / 2 : ℂ) * (N : ℂ) ^ (-w) + (w / 12) * (N : ℂ) ^ (-w - 1) -
            (w * (w + 1) * (w + 2) / 720) * (N : ℂ) ^ (-w - 3) := by
        funext w; exact zetaEM3_def N w
      rw [hfun]
      exact ((((hsum.fun_add ht1).fun_sub ht2).fun_add ht3).fun_sub ht4).differentiableWithinAt
    have hdiff_rem : DifferentiableOn ℂ (zetaEM3Rem N) U :=
      (differentiableOn_zetaEM3Rem hN).mono fun _ hz ↦ hz.1
    exact (hdiff_main.add hdiff_rem).analyticOnNhd hU_open
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun z ↦ zetaEM3 N z + zetaEM3Rem N z) := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hopen fun z hz ↦ riemannZeta_eq_em3_of_one_lt_re hN hz
  have h2U : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs hU_pre h2U hev ⟨hre, hne⟩

/-- Explicit error bound for the order-3 Euler–Maclaurin approximation `zetaEM3 N s`
on the open right half-plane `0 < s.re`, `s ≠ 1`, for every `N ≥ 1`. -/
theorem norm_riemannZeta_sub_zetaEM3_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re)
    (hne : s ≠ 1) :
    ‖riemannZeta s - zetaEM3 N s‖ ≤
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) /
        (4000 * (s.re + 4) * (N : ℝ) ^ (s.re + 4)) := by
  rw [riemannZeta_eq_zetaEM3_add_rem hN hre hne, add_sub_cancel_left, zetaEM3Rem_def, norm_mul,
    norm_neg, norm_mul, norm_mul, norm_mul, norm_mul]
  have hhas := (hasSum_telescope_rpow hN (by linarith : 0 < s.re + 4)).div_const (s.re + 4)
  have hhas2 := hhas.mul_left (1 / 4000 : ℝ)
  have htsum_bd : ‖∑' m : ℕ, ∫ u in (0 : ℝ)..1,
        (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
      (1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4)) := by
    calc ‖∑' m : ℕ, ∫ u in (0 : ℝ)..1,
            (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖
        ≤ ∑' m : ℕ, ‖∫ u in (0 : ℝ)..1,
            (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ norm_em5_term_le hN hre m) hhas2.summable)
      _ ≤ ∑' m : ℕ, (1 / 4000 : ℝ) *
            ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
              (s.re + 4)) :=
          Summable.tsum_le_tsum (fun m ↦ norm_em5_term_le hN hre m)
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun m ↦ norm_em5_term_le hN hre m) hhas2.summable)
            hhas2.summable
      _ = (1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4)) := hhas2.tsum_eq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrhs_eq :
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) *
        ((1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4))) =
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) /
        (4000 * (s.re + 4) * (N : ℝ) ^ (s.re + 4)) := by
    rw [Real.rpow_neg hNpos.le]
    field_simp [(Real.rpow_pos_of_pos hNpos _).ne', show s.re + 4 ≠ 0 by linarith]
  rw [← hrhs_eq]
  exact mul_le_mul_of_nonneg_left htsum_bd (by positivity)
end Nat.ExplicitPrimeAbundancy
end EulerMaclaurinZetaSlice

section KusminLandauSlice
namespace CircleMethod

/-! ### Smooth derivative-scale condition -/

section SmoothScale

/-- Smooth derivative-scale condition on $[B, B + h]$: $g$ is $C^\infty$ on $[B, B + h]$ and for
every $j \ge 1$ and $x \in [B, B + h]$,
$c_1(j) A B^{1 - j} \le |g^{(j)}(x)| \le c_2(j) A B^{1 - j}$ with $0 < c_1(j) \le c_2(j)$. -/
def HasSmoothDerivScale (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
    ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
      |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))

/-- Definitional equality for `CircleMethod.HasSmoothDerivScale`. -/
theorem hasSmoothDerivScale_def (g : ℝ → ℝ) (B h A : ℝ) (c₁ c₂ : ℕ → ℝ) :
    HasSmoothDerivScale g B h A c₁ c₂ =
      (ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
        ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
          |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ)))) := by rfl

/-- Unfolding equivalence for `CircleMethod.HasSmoothDerivScale`. -/
@[simp]
theorem hasSmoothDerivScale_iff {g : ℝ → ℝ} {B h A : ℝ} {c₁ c₂ : ℕ → ℝ} :
    HasSmoothDerivScale g B h A c₁ c₂ ↔
      ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧ ∀ j : ℕ, 1 ≤ j → 0 < c₁ j ∧ c₁ j ≤ c₂ j ∧
        ∀ x ∈ Set.Icc B (B + h), c₁ j * (A * B ^ (1 - (j : ℤ))) ≤ |iteratedDeriv j g x| ∧
          |iteratedDeriv j g x| ≤ c₂ j * (A * B ^ (1 - (j : ℤ))) := by rfl

end SmoothScale

/-! ### Discrete Kusmin--Landau inequality and van der Corput's $(1/2, 1/2)$ theorem -/

section KusminLandau

private lemma norm_inv_stdExp_sub_one_diff_eq {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : d₂ < 1) (hle : d₁ ≤ d₂) :
    ‖1 / (stdExp d₁ - 1) - 1 / (stdExp d₂ - 1)‖ =
      Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) -
        Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) := by
  have hsin1_pos : 0 < Real.sin (Real.pi * d₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd₁) (by nlinarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (Real.pi * d₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_lt_of_le hd₁ hle))
      (by nlinarith [Real.pi_pos])
  have hexp_inv : ∀ d : ℝ, 0 < Real.sin (Real.pi * d) →
      1 / (stdExp d - 1) = (-(1 / 2 : ℝ) : ℂ) -
        Complex.I * ((Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d)) : ℝ) : ℂ) := by
    intro d hsin
    set s : ℝ := Real.sin (Real.pi * d)
    set c : ℝ := Real.cos (Real.pi * d)
    have hne : stdExp d - 1 ≠ 0 := by
      intro hz
      have h0 : ‖stdExp d - 1‖ = 0 := by rw [hz, norm_zero]
      rw [show stdExp d = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) by
        rw [stdExp_def]; push_cast; ring_nf,
        Complex.norm_exp_I_mul_ofReal_sub_one,
        show 2 * Real.pi * d / 2 = Real.pi * d by ring, Real.norm_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hsin] at h0
      linarith
    rw [div_eq_iff hne]
    have hcis : stdExp d = ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I := by
      rw [stdExp_def, show (2 * Real.pi * Complex.I * d : ℂ) =
        ((2 * Real.pi * d : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
        show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul', Real.sin_two_mul]
    have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi * d)
    have hre : (-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) + (c / (2 * s)) * (2 * s * c) = 1 := by
      field_simp [hsin.ne']; nlinarith [hpyth]
    have him : (-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) = 0 := by
      field_simp [hsin.ne']; linear_combination -c * hpyth
    rw [hcis, show ((c ^ 2 - s ^ 2 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1 =
      ((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((-(1 / 2 : ℝ) : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) *
          (((c ^ 2 - s ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I) =
        ((-(1 / 2 : ℝ)) * (c ^ 2 - s ^ 2 - 1) : ℝ) -
          ((c / (2 * s)) * (2 * s * c) : ℝ) * Complex.I ^ 2 +
          (((-(1 / 2 : ℝ)) * (2 * s * c) - (c / (2 * s)) * (c ^ 2 - s ^ 2 - 1) : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
      Complex.I_sq, him, Complex.ofReal_zero, zero_mul, add_zero, mul_neg_one, sub_neg_eq_add,
      ← Complex.ofReal_add, hre, Complex.ofReal_one]
  have hsub : 1 / (stdExp d₁ - 1) - 1 / (stdExp d₂ - 1) =
      -Complex.I * ((Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) -
        Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) : ℝ) : ℂ) := by
    rw [hexp_inv d₁ hsin1_pos, hexp_inv d₂ hsin2_pos]; push_cast; ring
  have hanti : Real.cos (Real.pi * d₂) / (2 * Real.sin (Real.pi * d₂)) ≤
      Real.cos (Real.pi * d₁) / (2 * Real.sin (Real.pi * d₁)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hadd : Real.sin (Real.pi * (d₂ - d₁)) =
        Real.sin (Real.pi * d₂) * Real.cos (Real.pi * d₁) -
          Real.cos (Real.pi * d₂) * Real.sin (Real.pi * d₁) := by
      rw [show Real.pi * (d₂ - d₁) = Real.pi * d₂ - Real.pi * d₁ by ring, Real.sin_sub]
    have hsin_diff : 0 ≤ Real.sin (Real.pi * (d₂ - d₁)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hle))
        (by nlinarith [Real.pi_pos])
    linarith
  rw [hsub, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hanti)]

private lemma distInt_eq_self_of_mem_Ioo {u : ℝ} (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) :
    Real.distInt u = u := by
  refine le_antisymm (by simpa [abs_of_pos hu0] using Real.distInt_le_abs_sub_int u 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    rw [abs_of_pos (by linarith)]; linarith
  · simp [abs_of_pos hu0]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    rw [abs_of_neg (by linarith)]; linarith

private lemma abs_cot_half_le_inv_four_distInt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    |Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d))| ≤ 1 / (4 * Real.distInt d) := by
  have hsin_pos : 0 < Real.sin (Real.pi * d) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd0) (by nlinarith [Real.pi_pos])
  rcases le_or_gt d (1 / 2) with hlo | hhi
  · have hcos_nn : 0 ≤ Real.cos (Real.pi * d) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_ge : 2 * d ≤ Real.sin (Real.pi * d) := by
      have h1 := Real.mul_le_sin (x := Real.pi * d) (by positivity) (by nlinarith [Real.pi_pos])
      rwa [show 2 / Real.pi * (Real.pi * d) = 2 * d by field_simp [Real.pi_ne_zero]] at h1
    rw [abs_of_nonneg (div_nonneg hcos_nn (by positivity)), distInt_eq_self_of_mem_Ioo hd0 hlo]
    calc Real.cos (Real.pi * d) / (2 * Real.sin (Real.pi * d))
        ≤ 1 / (2 * Real.sin (Real.pi * d)) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)
      _ ≤ 1 / (4 * d) := one_div_le_one_div_of_le (by positivity) (by linarith)
  · set u : ℝ := 1 - d
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hu_half : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hcos_eq : Real.cos (Real.pi * d) = -Real.cos (Real.pi * u) := by
      rw [show Real.pi * d = Real.pi - Real.pi * u by dsimp [u]; ring, Real.cos_pi_sub]
    have hsin_eq : Real.sin (Real.pi * d) = Real.sin (Real.pi * u) := by
      rw [show Real.pi * d = Real.pi - Real.pi * u by dsimp [u]; ring, Real.sin_pi_sub]
    have hcos_u_nn : 0 ≤ Real.cos (Real.pi * u) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
      have h1 := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
      rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_ne_zero]] at h1
    have hdist : Real.distInt d = u := by
      rw [show Real.distInt d = Real.distInt u by
        dsimp [u]; rw [← Real.distInt_neg (1 - d), neg_sub, Real.distInt_sub_one]]
      exact distInt_eq_self_of_mem_Ioo hu0 hu_half
    rw [hcos_eq, hsin_eq, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg hcos_u_nn (by linarith [hsin_eq])), hdist]
    calc Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u))
        ≤ 1 / (2 * Real.sin (Real.pi * u)) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) (by linarith [hsin_eq])
      _ ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Discrete Kusmin--Landau inequality**: if the forward differences
$\Delta(n) = \varphi(n + 1) - \varphi(n)$ on $M < n < N$ are monotonic and lie in
$[k + \theta, k + 1 - \theta]$ for some integer $k \in \mathbb{Z}$ and $\theta \in (0, 1/2]$, then
$$\left|\sum_{M < n \le N} e(\varphi(n))\right| \le 1 + \frac{1}{\theta}.$$ -/
theorem norm_sum_Ioc_stdExp_le_kusminLandau {M N : ℕ} {φ : ℕ → ℝ} {k : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico (M + 1) N,
      (k : ℝ) + θ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₁ + 1) - φ n₁ ≤ φ (n₂ + 1) - φ n₂) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → φ (n₂ + 1) - φ n₂ ≤ φ (n₁ + 1) - φ n₁)) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤ 1 + 1 / θ := by
  by_cases hMN : N ≤ M + 1
  · have hsub : Finset.Ioc M N ⊆ {M + 1} := fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn; rw [Finset.mem_singleton]; omega
    calc ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖
        ≤ ((Finset.Ioc M N).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      _ ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      _ ≤ 1 + 1 / θ := le_add_of_nonneg_right (by positivity)
  push Not at hMN
  set d : ℕ → ℝ := fun n ↦ φ (n + 1) - φ n - k
  have hd_mem : ∀ n ∈ Finset.Ico (M + 1) N, θ ≤ d n ∧ d n ≤ 1 - θ := fun n hn ↦ by
    have h := hrange n hn; dsimp [d]; exact ⟨by linarith, by linarith⟩
  have hd_dist : ∀ n ∈ Finset.Ico (M + 1) N, θ ≤ Real.distInt (d n) := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := hd_mem n hn
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (d n)
    rw [hm]
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [abs_of_pos (by linarith)]; linarith
    · simp only [Int.cast_zero, sub_zero, abs_of_pos (lt_of_lt_of_le hθ0 h1)]; exact h1
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      rw [abs_of_neg (by linarith)]; linarith
  have hexp_ne : ∀ n ∈ Finset.Ico (M + 1) N, stdExp (d n) - 1 ≠ 0 := fun n hn hz ↦ by
    have h4 := four_mul_distInt_le_norm_stdExp_sub_one (d n)
    rw [hz, norm_zero] at h4; linarith [hd_dist n hn]
  have hstep_id : ∀ n ∈ Finset.Ico (M + 1) N,
      stdExp (φ n) = (stdExp (φ (n + 1)) - stdExp (φ n)) * (1 / (stdExp (d n) - 1)) :=
    fun n hn ↦ by
      have hshift : stdExp (φ (n + 1)) = stdExp (φ n) * stdExp (d n) := by
        rw [← stdExp_add, show φ n + d n = φ (n + 1) - (k : ℝ) by dsimp [d]; ring,
          stdExp_sub_intCast]
      rw [hshift, ← mul_sub_one, mul_assoc, mul_one_div_cancel (hexp_ne n hn), mul_one]
  set w : ℕ → ℂ := fun n ↦ 1 / (stdExp (d n) - 1)
  have hw_norm : ∀ n ∈ Finset.Ico (M + 1) N, ‖w n‖ ≤ 1 / (4 * θ) := fun n hn ↦ by
    dsimp [w]; rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (hd_dist n hn) (by positivity)).trans
        (four_mul_distInt_le_norm_stdExp_sub_one (d n)))
  set L : ℕ := N - 1
  have hML : M + 1 ≤ L := by omega
  have hNL : N = L + 1 := by omega
  have hIco_eq : Finset.Ico (M + 1) N = Finset.Icc (M + 1) L := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have habel : ∀ K : ℕ, M + 1 ≤ K →
      ∑ n ∈ Finset.Icc (M + 1) K, (stdExp (φ (n + 1)) - stdExp (φ n)) * w n =
        stdExp (φ (K + 1)) * w K - stdExp (φ (M + 1)) * w (M + 1) -
          ∑ n ∈ Finset.Ico (M + 1) K, stdExp (φ (n + 1)) * (w (n + 1) - w n) := by
    intro K hK; induction K with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = M
      · subst hr; simp [sub_zero]; ring
      · rw [show Finset.Icc (M + 1) (r + 1) = insert (r + 1) (Finset.Icc (M + 1) r) by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih (by omega),
          show Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]; ring
  rw [show Finset.Ioc M N = insert N (Finset.Icc (M + 1) L) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp; omega),
    Finset.sum_congr rfl (fun n hn ↦ hstep_id n (hIco_eq ▸ hn)), habel L hML, ← hNL]
  set cotHalf : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * d n) / (2 * Real.sin (Real.pi * d n))
  have hcot_abs : ∀ n ∈ Finset.Icc (M + 1) L, |cotHalf n| ≤ 1 / (4 * θ) := fun n hn ↦ by
    have hn' : n ∈ Finset.Ico (M + 1) N := hIco_eq ▸ hn
    obtain ⟨h1, h2⟩ := hd_mem n hn'
    exact (abs_cot_half_le_inv_four_distInt (lt_of_lt_of_le hθ0 h1) (by linarith)).trans
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (hd_dist n hn') (by positivity)))
  have htele_norm : ‖∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n)‖ ≤
      1 / (2 * θ) := by
    have hnorm_sum : ‖∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n)‖ ≤
        ∑ n ∈ Finset.Ico (M + 1) L, ‖w (n + 1) - w n‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, norm_stdExp, one_mul])
    have htele_sum : ∀ K : ℕ, M + 1 ≤ K →
        (∑ n ∈ Finset.Ico (M + 1) K, (cotHalf n - cotHalf (n + 1)) =
          cotHalf (M + 1) - cotHalf K) ∧
        (∑ n ∈ Finset.Ico (M + 1) K, (cotHalf (n + 1) - cotHalf n) =
          cotHalf K - cotHalf (M + 1)) := by
      intro K hK; induction K with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = M
        · subst hr; simp
        · obtain ⟨ih1, ih2⟩ := ih (by omega)
          have h2 : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih1, ih2]
          exact ⟨by ring, by ring⟩
    rcases hmono with hinc | hdec
    · have hterm_eq : ∀ n ∈ Finset.Ico (M + 1) L,
          ‖w (n + 1) - w n‖ = cotHalf n - cotHalf (n + 1) := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        have hn1 : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [norm_sub_rev]
        exact norm_inv_stdExp_sub_one_diff_eq (lt_of_lt_of_le hθ0 (hd_mem n hn1).1)
          (by linarith [(hd_mem (n + 1) hn2).2])
          (by dsimp [d]; linarith [hinc n hn1 (n + 1) hn2 (Nat.le_succ n)])
      rw [Finset.sum_congr rfl hterm_eq, (htele_sum L hML).1] at hnorm_sum
      linarith [hcot_abs (M + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hML⟩),
        hcot_abs L (Finset.mem_Icc.mpr ⟨hML, le_rfl⟩),
        le_abs_self (cotHalf (M + 1)), neg_le_abs (cotHalf L),
        show 1 / (4 * θ) + 1 / (4 * θ) = 1 / (2 * θ) by field_simp [hθ0.ne']; ring]
    · have hterm_eq : ∀ n ∈ Finset.Ico (M + 1) L,
          ‖w (n + 1) - w n‖ = cotHalf (n + 1) - cotHalf n := fun n hn ↦ by
        rw [Finset.mem_Ico] at hn
        have hn1 : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact norm_inv_stdExp_sub_one_diff_eq (lt_of_lt_of_le hθ0 (hd_mem (n + 1) hn2).1)
          (by linarith [(hd_mem n hn1).2])
          (by dsimp [d]; linarith [hdec n hn1 (n + 1) hn2 (Nat.le_succ n)])
      rw [Finset.sum_congr rfl hterm_eq, (htele_sum L hML).2] at hnorm_sum
      linarith [hcot_abs (M + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hML⟩),
        hcot_abs L (Finset.mem_Icc.mpr ⟨hML, le_rfl⟩),
        le_abs_self (cotHalf L), neg_le_abs (cotHalf (M + 1)),
        show 1 / (4 * θ) + 1 / (4 * θ) = 1 / (2 * θ) by field_simp [hθ0.ne']; ring]
  have hwL : ‖stdExp (φ N) * w L‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, norm_stdExp, one_mul]
    exact hw_norm L (hIco_eq ▸ Finset.mem_Icc.mpr ⟨hML, le_rfl⟩)
  have hwM : ‖stdExp (φ (M + 1)) * w (M + 1)‖ ≤ 1 / (4 * θ) := by
    rw [norm_mul, norm_stdExp, one_mul]
    exact hw_norm (M + 1) (hIco_eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, hML⟩)
  have h1 := norm_add_le (stdExp (φ N))
    (stdExp (φ N) * w L - stdExp (φ (M + 1)) * w (M + 1) -
      ∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n))
  have h2 := norm_sub_le (stdExp (φ N) * w L - stdExp (φ (M + 1)) * w (M + 1))
    (∑ n ∈ Finset.Ico (M + 1) L, stdExp (φ (n + 1)) * (w (n + 1) - w n))
  have h3 := norm_sub_le (stdExp (φ N) * w L) (stdExp (φ (M + 1)) * w (M + 1))
  rw [norm_stdExp] at h1
  linarith [show 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) = 1 / θ by field_simp [hθ0.ne']; ring]

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨
      (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have hlo := (hbd x hx).1; rw [hz, abs_zero] at hlo; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hlt0 : f x < 0 := by
      by_contra! hge0
      have hgt0 : 0 < f x := lt_of_le_of_ne hge0 (hne x hx).symm
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hneg.le, hgt0.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rw [abs_of_neg hlt0] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hgt0 : 0 < f x := by
      by_contra! hle0
      have hlt0 : f x < 0 := lt_of_le_of_ne hle0 (hne x hx)
      rcases le_total x x₀ with hle | hle
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle
          (hf.mono (Set.Icc_subset_Ioo hx.1 hx₀.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hx₀.2⟩ hz0
      · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle
          (hf.mono (Set.Icc_subset_Ioo hx₀.1 hx.2)) ⟨hlt0.le, hpos.le⟩
        exact hne z ⟨lt_of_lt_of_le hx₀.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hz0
    have hb := hbd x hx; rwa [abs_of_pos hgt0] at hb

private lemma exists_second_deriv_eq_second_diff {M N m : ℕ} {g : ℝ → ℝ}
    (hm : m ∈ Finset.Ico (M + 1) (N - 1))
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ∃ c ∈ Set.Ioo (M : ℝ) (N : ℝ),
      (g ((m + 2 : ℕ) : ℝ) - g ((m + 1 : ℕ) : ℝ)) -
        (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) = deriv (deriv g) c := by
  rw [Finset.mem_Ico] at hm
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hm_lt1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  have hm1_le_N : ((m + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show m + 2 ≤ N by omega)
  have hh_cont : ContinuousOn (fun t ↦ g (t + 1) - g t) (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
    (hcont_g.comp (f := fun t : ℝ ↦ t + 1) (continuous_id.add continuous_const).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1, show (M : ℝ) < m by exact_mod_cast hm.1],
        by linarith [hy.2, hm1_le_N]⟩).sub (hcont_g.mono (Set.Icc_subset_Icc
          (by exact_mod_cast (show M ≤ m by omega))
          (by exact_mod_cast (show m + 1 ≤ N by omega))))
  have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
      HasDerivAt (fun x ↦ g (x + 1) - g x) (deriv g (t + 1) - deriv g t) t := fun t ht ↦ by
    have ht0 : t ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨lt_trans (by exact_mod_cast (show M < m by omega)) ht.1,
        lt_trans ht.2 (by exact_mod_cast (show m + 1 < N by omega))⟩
    have ht1 : t + 1 ∈ Set.Ioo (M : ℝ) (N : ℝ) :=
      ⟨by linarith [ht0.1], by linarith [ht.2, hm1_le_N]⟩
    exact ((((hcd_at (t + 1) ht1).differentiableAt (by simp)).hasDerivAt).comp t
      ((hasDerivAt_id t).add_const 1)).sub
        (((hcd_at t ht0).differentiableAt (by simp)).hasDerivAt) |>.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g (x + 1) - g x)
    (fun t ↦ deriv g (t + 1) - deriv g t) hm_lt1 hh_cont hh_deriv
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun y hy ↦
    ⟨lt_of_lt_of_le (lt_trans (by exact_mod_cast (show M < m by omega)) hξ.1) hy.1,
      lt_of_le_of_lt hy.2 (by linarith [hξ.2, hm1_le_N])⟩
  have hcont_d1 : ContinuousOn (deriv g) (Set.Icc ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub hx))
      (by simp)).continuousAt).continuousWithinAt
  have hdiff_d1 : DifferentiableOn ℝ (deriv g) (Set.Ioo ξ (ξ + 1)) := fun x hx ↦
    ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x (hξ_sub ⟨hx.1.le, hx.2.le⟩))
      (by simp)).differentiableAt one_ne_zero).differentiableWithinAt
  obtain ⟨c, hc, hslope2⟩ := exists_deriv_eq_slope (deriv g) (by linarith : ξ < ξ + 1)
    hcont_d1 hdiff_d1
  refine ⟨c, hξ_sub ⟨hc.1.le, hc.2.le⟩, ?_⟩
  rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
    show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hslope1
  rw [show ξ + 1 - ξ = 1 by ring, div_one] at hslope2
  rw [show ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  linarith

private lemma continuousOn_second_deriv_Ioo {M N : ℕ} {g : ℝ → ℝ}
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ))) :
    ContinuousOn (deriv (deriv g)) (Set.Ioo (M : ℝ) (N : ℝ)) := fun x hx ↦ by
  have h1 : ContDiffAt ℝ ⊤ (deriv g) x :=
    ContDiffAt.derivWithin (m := ⊤) (hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (by simp)
  exact (ContDiffAt.derivWithin (m := (1 : ℕ)) h1 (by simp)).continuousAt.continuousWithinAt

private lemma norm_sum_stdExp_inc_second_deriv {M N : ℕ} {φ Δ : ℕ → ℝ} {lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam2 : 0 < lam2) (hU2_lt : U2 < Real.sqrt lam2)
    (hΔ_def : ∀ n, Δ n = φ (n + 1) - φ n)
    (hstep_lo : ∀ n ∈ Finset.Ico (M + 1) (N - 1), lam2 ≤ Δ (n + 1) - Δ n)
    (hstep_hi : ∀ n ∈ Finset.Ico (M + 1) (N - 1), Δ (n + 1) - Δ n ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (φ n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
  have hsqrt_pos : 0 < Real.sqrt lam2 := Real.sqrt_pos.mpr hlam2
  set θ : ℝ := min (1 / 4) (Real.sqrt lam2 / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_quarter : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_half : θ ≤ 1 / 2 := hθ_quarter.trans (by norm_num)
  have hθ_le_sqrt : 2 * θ ≤ Real.sqrt lam2 := by
    linarith [min_le_right (1 / 4) (Real.sqrt lam2 / 2)]
  have hinv_θ_le : 1 / θ ≤ 4 + 2 / Real.sqrt lam2 := by
    rcases le_total (1 / 4) (Real.sqrt lam2 / 2) with hle | hle
    · rw [show θ = 1 / 4 from min_eq_left hle]
      have : (0 : ℝ) ≤ 2 / Real.sqrt lam2 := by positivity
      linarith
    · rw [show θ = Real.sqrt lam2 / 2 from min_eq_right hle,
        show 1 / (Real.sqrt lam2 / 2) = 2 / Real.sqrt lam2 by field_simp [hsqrt_pos.ne']]
      linarith
  have hmono_diff : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
      Δ n₁ + (d : ℝ) * lam2 ≤ Δ (n₁ + d) ∧ Δ (n₁ + d) ≤ Δ n₁ + (d : ℝ) * U2 := by
    intro d; induction d with
    | zero => intro n₁ _ _; simp
    | succ r ih =>
      intro n₁ hn₁ hn₂
      obtain ⟨ih1, ih2⟩ := ih n₁ hn₁ (by omega)
      have hmem : n₁ + r ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hlo := hstep_lo (n₁ + r) hmem
      have hhi := hstep_hi (n₁ + r) hmem
      rw [← Nat.add_assoc]; push_cast; exact ⟨by linarith, by linarith⟩
  have hmono_pair : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
      n₁ ≤ n₂ → Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * lam2 ≤ Δ n₂ ∧
        Δ n₂ ≤ Δ n₁ + ((n₂ - n₁ : ℕ) : ℝ) * U2 := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rw [Finset.mem_Ico] at hn₁ hn₂
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    simpa [Nat.add_sub_cancel_left] using hmono_diff d n₁ hn₁.1 hn₂.2
  have hlam2_le_U2 : lam2 ≤ U2 := by
    have hmem : M + 1 ∈ Finset.Ico (M + 1) (N - 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    linarith [hstep_lo (M + 1) hmem, hstep_hi (M + 1) hmem]
  have hsqrt_lt_one : Real.sqrt lam2 < 1 := by
    have hlt : Real.sqrt lam2 * Real.sqrt lam2 < 1 * Real.sqrt lam2 := by
      rw [Real.mul_self_sqrt hlam2.le, one_mul]; exact hlam2_le_U2.trans_lt hU2_lt
    exact lt_of_mul_lt_mul_right hlt hsqrt_pos.le
  have hone_le_inv_sqrt : 1 ≤ 1 / Real.sqrt lam2 := (one_le_div hsqrt_pos).mpr hsqrt_lt_one.le
  set k₀ : ℤ := ⌊Δ (M + 1)⌋
  set k₁ : ℤ := ⌊Δ (N - 1)⌋ + 1
  have hk_range : ∀ n ∈ Finset.Ico (M + 1) N, (k₀ : ℝ) ≤ Δ n ∧ Δ n ≤ (k₁ : ℝ) := fun n hn ↦ by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_Ico] at hn
    have h1 := (hmono_pair (M + 1) hM_mem n (Finset.mem_Ico.mpr hn) hn.1).1
    have h2 := (hmono_pair n (Finset.mem_Ico.mpr hn) (N - 1) hN_mem (by omega)).1
    have hd1 : (0 : ℝ) ≤ ((n - (M + 1) : ℕ) : ℝ) * lam2 := by positivity
    have hd2 : (0 : ℝ) ≤ ((N - 1 - n : ℕ) : ℝ) * lam2 := by positivity
    exact ⟨(Int.floor_le (Δ (M + 1))).trans (by linarith),
      (by linarith : Δ n ≤ Δ (N - 1)).trans
        (by push_cast [k₁]; linarith [Int.lt_floor_add_one (Δ (N - 1))])⟩
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    have h := hk_range (M + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact_mod_cast h.1.trans h.2
  have hk_span : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 2 := by
    have hM_mem : M + 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hN_mem : N - 1 ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiff := (hmono_pair (M + 1) hM_mem (N - 1) hN_mem (by omega)).2
    have hlen : ((N - 1 - (M + 1) : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) := by
      exact_mod_cast (show N - 1 - (M + 1) ≤ N - M by omega)
    have hk0_gt : Δ (M + 1) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
    have hk1_le : (k₁ : ℝ) ≤ Δ (N - 1) + 1 := by
      dsimp [k₁]; push_cast; linarith [Int.floor_le (Δ (N - 1))]
    push_cast; nlinarith [lt_of_lt_of_le hlam2 hlam2_le_U2]
  set Ks : Finset ℤ := Finset.Icc k₀ k₁
  set Bset : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) - θ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + θ)
  set Gopen : ℤ → Finset ℕ := fun k ↦
    (Finset.Ico (M + 1) N).filter (fun n ↦ (k : ℝ) + θ < Δ n ∧ Δ n < (k : ℝ) + 1 - θ)
  have hdisj_BG : ∀ k₁' k₂' : ℤ, Disjoint (Bset k₁') (Gopen k₂') := fun k₁' k₂' ↦ by
    rw [Finset.disjoint_left]; intro n hnB hnG
    simp only [Bset, Gopen, Finset.mem_filter] at hnB hnG
    rcases lt_or_ge k₁' (k₂' + 1) with hlt | hge
    · have : (k₁' : ℝ) ≤ (k₂' : ℝ) := by exact_mod_cast Int.le_of_lt_add_one hlt
      linarith [hnB.2.2, hnG.2.1]
    · have : (k₂' : ℝ) + 1 ≤ (k₁' : ℝ) := by exact_mod_cast hge
      linarith [hnB.2.1, hnG.2.2]
  have hdisj_B : (Ks : Set ℤ).PairwiseDisjoint Bset := fun a _ b _ hab ↦ by
    change Disjoint (Bset a) (Bset b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Bset, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_quarter]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_quarter]
  have hdisj_G : (Ks : Set ℤ).PairwiseDisjoint Gopen := fun a _ b _ hab ↦ by
    change Disjoint (Gopen a) (Gopen b); rw [Finset.disjoint_left]; intro n hna hnb
    simp only [Gopen, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hna.2.2, hnb.2.1, hθ_pos]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [hna.2.1, hnb.2.2, hθ_pos]
  have hpart : Finset.Ico (M + 1) N = Ks.biUnion Bset ∪ Ks.biUnion Gopen := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Bset, Gopen, Finset.mem_filter, Ks,
      Finset.mem_Icc]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk_range n hn
      set m : ℤ := ⌊Δ n⌋
      have hm_le : (m : ℝ) ≤ Δ n := Int.floor_le (Δ n)
      have hm_gt : Δ n < (m : ℝ) + 1 := Int.lt_floor_add_one (Δ n)
      have hm_k₀ : k₀ ≤ m := by
        by_contra! hlt
        have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hm_k₁ : m ≤ k₁ := Int.floor_le_iff.mpr (by linarith)
      by_cases hleft : Δ n ≤ (m : ℝ) + θ
      · exact Or.inl ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, hleft⟩⟩
      · by_cases hright : (m : ℝ) + 1 - θ ≤ Δ n
        · have hm1_k₁ : m + 1 ≤ k₁ := by
            by_contra! hgt
            have : (m : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by exact_mod_cast hgt
            linarith [hθ_quarter]
          exact Or.inl ⟨m + 1, ⟨by omega, hm1_k₁⟩, hn,
            ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · exact Or.inr ⟨m, ⟨hm_k₀, hm_k₁⟩, hn, ⟨by linarith, by linarith⟩⟩
    · rintro (⟨k, _, hn, _⟩ | ⟨k, _, hn, _⟩) <;> exact hn
  have hB_card : ∀ k ∈ Ks, ((Bset k).card : ℝ) ≤ 2 * θ / lam2 + 1 := fun k _ ↦ by
    by_cases hne : (Bset k).Nonempty
    · set u := (Bset k).min' hne
      set v := (Bset k).max' hne
      have hu_mem := Finset.min'_mem (Bset k) hne
      have hv_mem := Finset.max'_mem (Bset k) hne
      have huv : u ≤ v := Finset.min'_le (Bset k) _ hv_mem
      have hsub : Bset k ⊆ Finset.Icc u v := fun n hn ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hn, Finset.le_max' _ _ hn⟩
      have hcard_le : ((Bset k).card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1 := by
        have h1 : (Bset k).card ≤ v + 1 - u :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        exact_mod_cast h1.trans_eq (by omega)
      simp only [Bset, Finset.mem_filter] at hu_mem hv_mem
      have hstep := (hmono_pair u hu_mem.1 v hv_mem.1 huv).1
      have hdiv : ((v - u : ℕ) : ℝ) ≤ 2 * θ / lam2 :=
        (le_div_iff₀ hlam2).mpr (by linarith [hu_mem.2.1, hv_mem.2.2])
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hG_sum : ∀ k ∈ Ks, ‖∑ n ∈ Gopen k, stdExp (φ n)‖ ≤ 1 + 1 / θ := fun k _ ↦ by
    have hmono_Δ : ∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → Δ n₁ ≤ Δ n₂ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
      have h := (hmono_pair n₁ hn₁ n₂ hn₂ hle).1
      have : (0 : ℝ) ≤ ((n₂ - n₁ : ℕ) : ℝ) * lam2 := by positivity
      linarith
    by_cases hne : (Gopen k).Nonempty
    · let u₀ := (Gopen k).min' hne; let u := u₀ - 1; let v := (Gopen k).max' hne
      have hu₀_mem : u₀ ∈ Gopen k := Finset.min'_mem (Gopen k) hne
      have hv_mem : v ∈ Gopen k := Finset.max'_mem (Gopen k) hne
      have hu₀_Ico : M + 1 ≤ u₀ ∧ u₀ < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hu₀_mem).1
      have hv_Ico : M + 1 ≤ v ∧ v < N := Finset.mem_Ico.mp (Finset.mem_filter.mp hv_mem).1
      have hu₀_bd := (Finset.mem_filter.mp hu₀_mem).2; have hv_bd := (Finset.mem_filter.mp hv_mem).2
      have hG_eq : Gopen k = Finset.Ioc u v := by
        ext n; refine ⟨fun hn ↦ Finset.mem_Ioc.mpr
          ⟨by have := Finset.min'_le (Gopen k) n hn; omega, Finset.le_max' (Gopen k) n hn⟩,
          fun hn ↦ ?_⟩
        rw [Finset.mem_Ioc] at hn
        have hn_Ico : n ∈ Finset.Ico (M + 1) N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨hn_Ico,
          lt_of_lt_of_le hu₀_bd.1 (hmono_Δ u₀ (Finset.mem_Ico.mpr hu₀_Ico) n hn_Ico (by omega)),
          lt_of_le_of_lt (hmono_Δ n hn_Ico v (Finset.mem_Ico.mpr hv_Ico) hn.2) hv_bd.2⟩
      rw [hG_eq]
      refine norm_sum_Ioc_stdExp_le_kusminLandau (k := k) hθ_pos hθ_half (fun n hn ↦ ?_) (Or.inl ?_)
      · rw [Finset.mem_Ico] at hn
        have hn_bd := (Finset.mem_filter.mp (by rw [hG_eq, Finset.mem_Ioc]; omega : n ∈ Gopen k)).2
        rw [← hΔ_def n]; exact ⟨hn_bd.1.le, hn_bd.2.le⟩
      · intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
        rw [← hΔ_def n₁, ← hΔ_def n₂]
        exact hmono_Δ n₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          n₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; positivity
  rw [show Finset.Ioc M N = insert N (Finset.Ico (M + 1) N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp)]
  have hdisj_union : Disjoint (Ks.biUnion Bset) (Ks.biUnion Gopen) := by
    rw [Finset.disjoint_biUnion_left]; intro k₁' _
    rw [Finset.disjoint_biUnion_right]; intro k₂' _; exact hdisj_BG k₁' k₂'
  rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_B, Finset.sum_biUnion hdisj_G]
  have hB_norm : ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by
    have h2θ_lam : 2 * θ / lam2 ≤ 1 / Real.sqrt lam2 := by
      rw [div_le_div_iff₀ hlam2 hsqrt_pos, one_mul, show 2 * θ * Real.sqrt lam2 ≤ lam2 ↔
        2 * θ * Real.sqrt lam2 ≤ Real.sqrt lam2 * Real.sqrt lam2
        by rw [Real.mul_self_sqrt hlam2.le]]
      exact mul_le_mul_of_nonneg_right hθ_le_sqrt hsqrt_pos.le
    calc ‖∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)‖
        ≤ ∑ k ∈ Ks, ((Bset k).card : ℝ) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans_eq (by simp))
      _ ≤ ∑ _k ∈ Ks, (1 / Real.sqrt lam2 + 1) := Finset.sum_le_sum fun k hk ↦
          (hB_card k hk).trans (by linarith)
      _ = (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_norm : ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖ ≤
      (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) :=
    calc ‖∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n)‖
        ≤ ∑ _k ∈ Ks, (5 + 2 / Real.sqrt lam2) := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ (hG_sum k hk).trans (by linarith))
      _ = (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKs_card : (Ks.card : ℝ) ≤ ((N - M : ℕ) : ℝ) * U2 + 3 := by
    have hcard_eq : (Ks.card : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) + 1 := by
      dsimp [Ks]; rw [Int.card_Icc k₀ k₁]
      have hcastR : (((k₁ + 1 - k₀).toNat : ℕ) : ℝ) = ((k₁ + 1 - k₀ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (a := k₁ + 1 - k₀) (by omega)
      rw [hcastR]; push_cast; ring
    linarith
  have hfactor_le : 6 + 3 / Real.sqrt lam2 ≤ 9 / Real.sqrt lam2 := by
    have : 6 ≤ 6 / Real.sqrt lam2 := by
      rw [show 6 / Real.sqrt lam2 = 6 * (1 / Real.sqrt lam2) by ring]
      exact le_mul_of_one_le_right (by norm_num) hone_le_inv_sqrt
    linarith [show 6 / Real.sqrt lam2 + 3 / Real.sqrt lam2 = 9 / Real.sqrt lam2 by ring]
  have htri1 := norm_add_le (stdExp (φ N))
    ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) + ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  have htri2 := norm_add_le (∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n))
    (∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))
  rw [norm_stdExp] at htri1
  have hsum_BG : ‖stdExp (φ N) + ((∑ k ∈ Ks, ∑ n ∈ Bset k, stdExp (φ n)) +
        ∑ k ∈ Ks, ∑ n ∈ Gopen k, stdExp (φ n))‖ ≤
      1 + (Ks.card : ℝ) * (9 / Real.sqrt lam2) := by
    have h1 : (Ks.card : ℝ) * (1 / Real.sqrt lam2 + 1) + (Ks.card : ℝ) * (5 + 2 / Real.sqrt lam2) =
        (Ks.card : ℝ) * (6 + 3 / Real.sqrt lam2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hfactor_le (Nat.cast_nonneg Ks.card)
    linarith
  have h2 : (Ks.card : ℝ) * (9 / Real.sqrt lam2) ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 := by
    have hm := mul_le_mul_of_nonneg_right hKs_card (by positivity : 0 ≤ 9 / Real.sqrt lam2)
    linarith [show (((N - M : ℕ) : ℝ) * U2 + 3) * (9 / Real.sqrt lam2) =
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 27 / Real.sqrt lam2 by ring]
  linarith [hone_le_inv_sqrt, show 1 / Real.sqrt lam2 + 27 / Real.sqrt lam2 =
    28 / Real.sqrt lam2 by ring]

private lemma norm_sum_stdExp_le_first_deriv {M N : ℕ} {g : ℝ → ℝ} {lam1 U1 lam2 U2 : ℝ}
    (hMN : M + 2 < N) (hlam1 : 0 < lam1) (hU1_le : U1 ≤ 1 / 4) (hlam2 : 0 < lam2)
    (hcd : ContDiffOn ℝ ⊤ g (Set.Icc (M : ℝ) (N : ℝ)))
    (hd1 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam1 ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ U1)
    (hd2 : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2) :
    ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ 1 + 1 / lam1 := by
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hcd_at : ∀ x ∈ Set.Ioo (M : ℝ) (N : ℝ), ContDiffAt ℝ ⊤ g x :=
    fun x hx ↦ hcd.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_g : ContinuousOn g (Set.Icc (M : ℝ) (N : ℝ)) := hcd.continuousOn
  have hcont_d1 : ContinuousOn (deriv g) (Set.Ioo (M : ℝ) (N : ℝ)) :=
    fun x hx ↦ ((ContDiffAt.derivWithin (m := (1 : ℕ)) (hcd_at x hx)
      (by simp)).continuousAt).continuousWithinAt
  have hlam1_le_quarter : lam1 ≤ 1 / 4 := by
    have hM_bd := hd1 M ⟨le_rfl, hMN_lt.le⟩; linarith [hM_bd.1, hM_bd.2]
  have hd1_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam1 hcont_d1
    (fun x hx ↦ by simpa [iteratedDeriv_one] using hd1 x ⟨hx.1.le, hx.2.le⟩)
  have hd2_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam2
    (continuousOn_second_deriv_Ioo hcd)
    (fun x hx ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2 x ⟨hx.1.le, hx.2.le⟩)
  have hmono_Δ : (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ)) ∨
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N,
        n₁ ≤ n₂ → g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) ≤ g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ)) := by
    rcases hd2_sign with hd2_pos | hd2_neg
    · refine Or.inl ?_
      have hinc_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤
            g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_pos c hc).1
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hinc_step d n₁ hn₁.1 hn₂.2
    · refine Or.inr ?_
      have hdec_step : ∀ (d n₁ : ℕ), M + 1 ≤ n₁ → n₁ + d < N →
          g ((n₁ + d + 1 : ℕ) : ℝ) - g ((n₁ + d : ℕ) : ℝ) ≤
            g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) := by
        intro d; induction d with
        | zero => intro n₁ _ _; simp
        | succ r ih =>
          intro n₁ hn₁ hn₂
          obtain ⟨c, hc, hceq⟩ := exists_second_deriv_eq_second_diff
            (m := n₁ + r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hcd
          have := (hd2_neg c hc).2
          have ih' := ih n₁ hn₁ (by omega)
          rw [show n₁ + (r + 1) + 1 = n₁ + r + 2 by omega,
            show n₁ + (r + 1) = n₁ + r + 1 by omega]; linarith
      intro n₁ hn₁ n₂ hn₂ hle; rw [Finset.mem_Ico] at hn₁ hn₂
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hdec_step d n₁ hn₁.1 hn₂.2
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Ioo (M : ℝ) (N : ℝ), g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = deriv g ξ := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hsub : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    have hdiff_on : DifferentiableOn ℝ g (Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ ((hcd_at x ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hx.1,
        lt_of_lt_of_le hx.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩).differentiableAt
        (by simp)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt (hcont_g.mono hsub) hdiff_on
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨ξ, ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hξ.1,
      lt_of_lt_of_le hξ.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩, hslope.symm⟩
  rcases hd1_sign with hd1_pos | hd1_neg
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam1 (hlam1_le_quarter.trans (by norm_num))
      (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_pos ξ hξ
    rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
  · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam1
      (hlam1_le_quarter.trans (by norm_num)) (fun n hn ↦ ?_) hmono_Δ
    obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, h2⟩ := hd1_neg ξ hξ
    rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩

/-- **Van der Corput's $(1/2, 1/2)$ exponential sum theorem** (Graham--Kolesnik Theorem 2.2):
if $g$ is $C^\infty$ on $[B, B + h]$ ($B \ge 1$, $1 \le h \le B$, $A > 0$) and satisfies
`CircleMethod.HasSmoothDerivScale g B h A c₁ c₂`, then
$$\left|\sum_{\lfloor B \rfloor < n \le \lfloor B + h \rfloor} e(g(n))\right| \le
\left(\frac{18 c_2(2) + 112 c_2(1)}{\sqrt{c_1(2)}} + \frac{1}{c_1(1)} + 3\right)
\bigl(A^{1/2} B^{1/2} + A^{-1}\bigr).$$ -/
theorem norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale {g : ℝ → ℝ} {B h A : ℝ}
    {c₁ c₂ : ℕ → ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hscale : HasSmoothDerivScale g B h A c₁ c₂) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      ((18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3) *
        (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
  rcases hasSmoothDerivScale_iff.mp hscale with ⟨hcd, hderivs⟩
  obtain ⟨hc1_1_pos, hc1_le_c2_1, hd1_bd⟩ := hderivs 1 le_rfl
  obtain ⟨hc1_2_pos, hc1_le_c2_2, hd2_bd⟩ := hderivs 2 (by decide)
  have hc2_1_pos : 0 < c₂ 1 := lt_of_lt_of_le hc1_1_pos hc1_le_c2_1
  have hc2_2_pos : 0 < c₂ 2 := lt_of_lt_of_le hc1_2_pos hc1_le_c2_2
  have hB_pos : 0 < B := by linarith
  set C_vdc : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2)
  have hCvdc_pos : 0 < C_vdc := by positivity
  set C₀ : ℝ := C_vdc + 1 / c₁ 1 + 3
  have hC₀_ge3 : 3 ≤ C₀ := by dsimp [C₀]; linarith [show 0 ≤ 1 / c₁ 1 by positivity]
  have hsum_ge_one : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · have : 1 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1 (by norm_num))
          (Real.one_le_rpow hB (by norm_num))
      linarith [inv_nonneg.mpr hA.le]
    · linarith [(one_le_inv₀ hA).mpr hA1.le,
        show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N ≤ M + 2
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 3 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    exact ((norm_sum_le _ _).trans_eq (by simp)).trans
      (hcard.trans ((by linarith : (3 : ℝ) ≤ C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hsum_ge_one (by linarith))))
  push Not at hMN
  have hM_ge_B : B ≤ (M : ℝ) := by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
  have hN_le_Bh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hM_ge_B hN_le_Bh
  rw [show Finset.Ioc M₀ N = insert M (Finset.Ioc M N) by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega,
    Finset.sum_insert (by simp)]
  have htri_M : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  set lam2 : ℝ := c₁ 2 * (A * B⁻¹); set U2 : ℝ := c₂ 2 * (A * B⁻¹)
  have hlam2_pos : 0 < lam2 := by positivity
  have hd2_on_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam2 ≤ |iteratedDeriv 2 g x| ∧ |iteratedDeriv 2 g x| ≤ U2 := fun x hx ↦ by
    simpa [lam2, U2, show (1 - (2 : ℤ) : ℤ) = -1 by decide, zpow_neg_one] using
      hd2_bd x (hsub_Icc hx)
  by_cases hA_small : c₂ 1 * A ≤ 1 / 4
  · have hd1_MN : ∀ x ∈ Set.Icc (M : ℝ) (N : ℝ),
        c₁ 1 * A ≤ |iteratedDeriv 1 g x| ∧ |iteratedDeriv 1 g x| ≤ c₂ 1 * A := fun x hx ↦ by
      simpa [Nat.cast_one, sub_self, zpow_zero, mul_one] using hd1_bd x (hsub_Icc hx)
    have hkl := norm_sum_stdExp_le_first_deriv hMN (mul_pos hc1_1_pos hA) hA_small hlam2_pos
      (hcd.mono hsub_Icc) hd1_MN hd2_on_MN
    have hinv_eq : 1 / (c₁ 1 * A) = (1 / c₁ 1) * A⁻¹ := by field_simp [hc1_1_pos.ne', hA.ne']
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 2 + (1 / c₁ 1) * A⁻¹ := by linarith [htri_M, hkl, hinv_eq]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]
          nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity,
            show 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) by positivity]
  push Not at hA_small
  have hNM_le : ((N - M : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.cast_sub (R := ℝ) (show M ≤ N by omega)]
  have hsqrt_lam2 : Real.sqrt lam2 = Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [lam2]
    rw [Real.sqrt_mul hc1_2_pos.le, Real.sqrt_mul hA.le, Real.sqrt_eq_rpow A, Real.sqrt_inv,
      Real.sqrt_eq_rpow B, ← Real.rpow_neg hB_pos.le, mul_assoc]
  have hU_div : U2 / Real.sqrt lam2 =
      (c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)) := by
    dsimp [U2]; rw [hsqrt_lam2]
    have hA_half : A / A ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_sub hA]; norm_num
    have hB_half : B⁻¹ / B ^ (-(1 / 2 : ℝ)) = B ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_sub hB_pos]; norm_num
    rw [show c₂ 2 * (A * B⁻¹) / (Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (c₂ 2 / Real.sqrt (c₁ 2)) * (A / A ^ (1 / 2 : ℝ)) * (B⁻¹ / B ^ (-(1 / 2 : ℝ))) by ring,
      hA_half, hB_half]
  have hB_prod : B * B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos]; norm_num
  by_cases hU2_big : Real.sqrt lam2 ≤ U2
  · have hratio : 1 ≤ U2 / Real.sqrt lam2 := (one_le_div (Real.sqrt_pos.mpr hlam2_pos)).mpr hU2_big
    have htriv : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
        (2 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
      calc ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
          ≤ ((N - M : ℕ) : ℝ) * (U2 / Real.sqrt lam2) :=
            ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Ioc])).trans
              (le_mul_of_one_le_right (Nat.cast_nonneg _) hratio)
        _ ≤ (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) := by
            rw [hU_div]; exact mul_le_mul_of_nonneg_right hNM_le (by positivity)
        _ = (2 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
            rw [show (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
              (2 * c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
              hB_prod, mul_assoc]
    have hc_le : 2 * c₂ 2 / Real.sqrt (c₁ 2) ≤ C_vdc :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
        ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          linarith [htri_M, htriv.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))]
      _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
          dsimp [C₀]; nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity]
  push Not at hU2_big
  have hMN_lt : (M : ℝ) < N := by exact_mod_cast (show M < N by omega)
  have hsign := const_sign_of_continuousOn_Ioo hMN_lt hlam2_pos
    (continuousOn_second_deriv_Ioo (hcd.mono hsub_Icc))
    (fun x hx ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2_on_MN x ⟨hx.1.le, hx.2.le⟩)
  have hMN_bound : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 + 28 / Real.sqrt lam2 := by
    rcases hsign with hpos | hneg
    · exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ g n)
        (Δ := fun n ↦ g ((n + 1 : ℕ) : ℝ) - g (n : ℝ)) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).1)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          rw [heq]; exact (hpos c hc).2)
    · rw [show ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ = ‖∑ n ∈ Finset.Ioc M N, stdExp (-g n)‖ by
        rw [← norm_star, star_sum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (g n)]
      exact norm_sum_stdExp_inc_second_deriv (φ := fun n ↦ -g n)
        (Δ := fun n ↦ (-g ((n + 1 : ℕ) : ℝ)) - (-g (n : ℝ))) hMN hlam2_pos hU2_big (fun _ ↦ rfl)
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).2])
        (fun m hm ↦ by
          obtain ⟨c, hc, heq⟩ := exists_second_deriv_eq_second_diff hm (hcd.mono hsub_Icc)
          linarith [(hneg c hc).1])
  have hterm1 : 9 * ((N - M : ℕ) : ℝ) * U2 / Real.sqrt lam2 ≤
      (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    rw [mul_div_assoc, hU_div]
    calc 9 * ((N - M : ℕ) : ℝ) *
          ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ)))
        ≤ 9 * (2 * B) * ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_le (by norm_num))
            (by positivity)
      _ = (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
          rw [show 9 * (2 * B) *
              ((c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
            (18 * c₂ 2 / Real.sqrt (c₁ 2)) * A ^ (1 / 2 : ℝ) * (B * B ^ (-(1 / 2 : ℝ))) by ring,
            hB_prod, mul_assoc]
  have hterm2 : 28 / Real.sqrt lam2 ≤
      (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
    have hA_inv_le : 1 / A ^ (1 / 2 : ℝ) ≤ 4 * c₂ 1 * A ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hA _), mul_assoc, ← Real.rpow_add hA,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      linarith [hA_small]
    have hB_inv_eq : 1 / B ^ (-(1 / 2 : ℝ)) = B ^ (1 / 2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg hB_pos.le, neg_neg]
    rw [hsqrt_lam2, show 28 / (Real.sqrt (c₁ 2) * A ^ (1 / 2 : ℝ) * B ^ (-(1 / 2 : ℝ))) =
      (28 / Real.sqrt (c₁ 2)) * (1 / A ^ (1 / 2 : ℝ)) * (1 / B ^ (-(1 / 2 : ℝ))) by ring, hB_inv_eq]
    calc (28 / Real.sqrt (c₁ 2)) * (1 / A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ)
        ≤ (28 / Real.sqrt (c₁ 2)) * (4 * c₂ 1 * A ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by gcongr
      _ = (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by ring
  calc ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖
      ≤ 1 + C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) := by
        linarith [htri_M, hMN_bound, hterm1, hterm2,
          show (18 * c₂ 2 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) +
            (112 * c₂ 1 / Real.sqrt (c₁ 2)) * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) =
            C_vdc * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) by dsimp [C_vdc]; ring]
    _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := by
        dsimp [C₀]
        nlinarith [hsum_ge_one, inv_nonneg.mpr hA.le, show 0 ≤ 1 / c₁ 1 by positivity]

end KusminLandau

end CircleMethod
end KusminLandauSlice

section WeylSubconvexitySlice
namespace RiemannZeta

/-! ### Phase identities and smooth derivative scales -/

private lemma cpow_neg_I_eq_stdExp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      CircleMethod.stdExp (-(t / (2 * Real.pi)) * Real.log n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), CircleMethod.stdExp_def]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma cpow_neg_half_sub_I_eq {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : -((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
      (-(1 / 2 : ℂ)) + (-(Complex.I * (t : ℂ))) := by ring
  rw [hexp, Complex.cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast]
  congr 2
  push_cast
  ring

private lemma iteratedDeriv_const_mul_log (c : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) (fun u : ℝ ↦ c * Real.log u) x =
        c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-((k + 1 : ℕ) : ℤ))
  | 0, x, hx => by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt (fun u : ℝ ↦ c * Real.log u) (c * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul c
    rw [hd.deriv]
    simp
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ c * Real.log u) =ᶠ[nhds x]
        fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * u ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      exact iteratedDeriv_const_mul_log c k hu
    rw [hev.deriv_eq,
      ((hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')).const_mul _).deriv,
      Nat.factorial_succ,
      show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 1 + 1 : ℕ) : ℤ) by omega]
    push_cast
    ring

private lemma iteratedDeriv_const_mul_log_diff (c h : ℝ) (hh : 0 ≤ h) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u)) x =
        c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))
  | 0, x, hx => by
    rw [iteratedDeriv_one]
    have hxh : 0 < x + h := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (u + h)) (x + h)⁻¹ x := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp (𝕜 := ℝ) x (Real.hasDerivAt_log hxh.ne') ((hasDerivAt_id x).add_const h)
    have hd : HasDerivAt (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u))
        (c * ((x + h)⁻¹ - x⁻¹)) x := (hd1.sub (Real.hasDerivAt_log hx.ne')).const_mul c
    rw [hd.deriv]
    simp
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hxh : 0 < x + h := by linarith
    have hev : iteratedDeriv (k + 1) (fun u : ℝ ↦ c * (Real.log (u + h) - Real.log u)) =ᶠ[nhds x]
        fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((u + h) ^ (-((k + 1 : ℕ) : ℤ)) - u ^ (-((k + 1 : ℕ) : ℤ))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      exact iteratedDeriv_const_mul_log_diff c h hh k hu
    let m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u + h) ^ m) ((m : ℝ) * (x + h) ^ (m - 1)) x := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp (𝕜 := ℝ) x (hasDerivAt_zpow m (x + h) (Or.inl hxh.ne'))
          ((hasDerivAt_id x).add_const h)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
      hasDerivAt_zpow m x (Or.inl hx.ne')
    have hd : HasDerivAt
        (fun u : ℝ ↦ c * (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((u + h) ^ m - u ^ m))
        (c * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          ((m : ℝ) * (x + h) ^ (m - 1) - (m : ℝ) * x ^ (m - 1))) x :=
      (hd1.sub hd2).const_mul _
    rw [hev.deriv_eq, hd.deriv, Nat.factorial_succ]
    have hm1 : m - 1 = -((k + 1 + 1 : ℕ) : ℤ) := by dsimp [m]; omega
    rw [hm1]
    dsimp [m]
    push_cast
    ring

private lemma hasSmoothDerivScale_neg_log {t B Δ : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hΔB : Δ ≤ B) :
    CircleMethod.HasSmoothDerivScale (fun u : ℝ ↦ -(t / (2 * Real.pi)) * Real.log u)
      B Δ (t / (2 * Real.pi * B))
      (fun j ↦ ((j - 1).factorial : ℝ) / (2 : ℝ) ^ j)
      (fun j ↦ ((j - 1).factorial : ℝ)) := by
  have hBpos : 0 < B := by linarith
  rw [CircleMethod.hasSmoothDerivScale_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    exact (contDiffAt_const.mul (Real.contDiffAt_log.mpr hxpos.ne')).contDiffWithinAt
  · have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (j - 1))
    refine ⟨div_pos hfac_pos (by positivity),
      div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    have hx2B : x ≤ 2 * B := by linarith [hx.2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [iteratedDeriv_const_mul_log (-(t / (2 * Real.pi))) k hxpos, Nat.add_sub_cancel]
    have habs : |-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        x ^ (-((k + 1 : ℕ) : ℤ))| =
        (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < t / (2 * Real.pi)),
        abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), zpow_neg, zpow_natCast, abs_inv,
        abs_of_pos (pow_pos hxpos _)]
      ring
    have hscale_eq : t / (2 * Real.pi * B) * B ^ (1 - ((k + 1 : ℕ) : ℤ)) =
        (t / (2 * Real.pi)) / B ^ (k + 1) := by
      rw [show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = 1 + (-((k + 1 : ℕ) : ℤ)) by omega,
        zpow_add₀ hBpos.ne', zpow_one, zpow_neg, zpow_natCast]
      field_simp [Real.pi_ne_zero, hBpos.ne']
    rw [habs, hscale_eq]
    constructor
    · calc ((k.factorial : ℝ) / (2 : ℝ) ^ (k + 1)) * (t / (2 * Real.pi) / B ^ (k + 1))
          = (t / (2 * Real.pi)) * (k.factorial : ℝ) / (2 * B) ^ (k + 1) := by
            rw [mul_pow]; ring
        _ ≤ (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hxpos _)
              (pow_le_pow_left₀ hxpos.le hx2B (k + 1))
    · calc (t / (2 * Real.pi)) * (k.factorial : ℝ) / x ^ (k + 1)
          ≤ (t / (2 * Real.pi)) * (k.factorial : ℝ) / B ^ (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hBpos _)
              (pow_le_pow_left₀ hBpos.le hx.1 (k + 1))
        _ = (k.factorial : ℝ) * (t / (2 * Real.pi) / B ^ (k + 1)) := by ring

private lemma zpow_neg_sub_mvt {j : ℕ} {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo x (x + h),
      x ^ (-(j : ℤ)) - (x + h) ^ (-(j : ℤ)) =
        (j : ℝ) * h * ξ ^ (-((j + 1 : ℕ) : ℤ)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-(j : ℤ))) (Set.Icc x (x + h)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    exact (hasDerivAt_zpow (-(j : ℤ)) u (Or.inl hu0.ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo x (x + h),
      HasDerivAt (fun v : ℝ ↦ v ^ (-(j : ℤ)))
        ((-(j : ℝ)) * u ^ (-((j + 1 : ℕ) : ℤ))) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hx hu.1
    have hd := hasDerivAt_zpow (-(j : ℤ)) u (Or.inl hu0.ne')
    refine hd.congr_deriv ?_
    rw [show (-(j : ℤ) : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by omega]
    push_cast
    ring
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun v : ℝ ↦ v ^ (-(j : ℤ)))
      (fun u : ℝ ↦ (-(j : ℝ)) * u ^ (-((j + 1 : ℕ) : ℤ))) (by linarith) hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  rw [add_sub_cancel_left] at hslope
  have hmul : (-(j : ℝ)) * ξ ^ (-((j + 1 : ℕ) : ℤ)) * h =
      (x + h) ^ (-(j : ℤ)) - x ^ (-(j : ℤ)) := (eq_div_iff hh.ne').mp hslope
  linarith

private lemma hasSmoothDerivScale_neg_log_diff {t B Δ h : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hΔB : Δ ≤ B) (hh0 : 0 < h) (hhB : h ≤ B) :
    CircleMethod.HasSmoothDerivScale
      (fun u : ℝ ↦ -(t / (2 * Real.pi)) * (Real.log (u + h) - Real.log u))
      B Δ (t * h / (2 * Real.pi * B ^ 2))
      (fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1))
      (fun j ↦ (j.factorial : ℝ)) := by
  have hBpos : 0 < B := by linarith
  rw [CircleMethod.hasSmoothDerivScale_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj ↦ ?_⟩
  · have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    have hxh : 0 < x + h := by linarith
    have h1 : ContDiffAt ℝ ⊤ (fun u : ℝ ↦ Real.log (u + h)) x :=
      (Real.contDiffAt_log.mpr hxh.ne').comp x (contDiffAt_id.add contDiffAt_const)
    exact (contDiffAt_const.mul (h1.sub (Real.contDiffAt_log.mpr hxpos.ne'))).contDiffWithinAt
  · have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    refine ⟨div_pos hfac_pos (by positivity),
      div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le hBpos hx.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [iteratedDeriv_const_mul_log_diff (-(t / (2 * Real.pi))) h hh0.le k hxpos]
    obtain ⟨ξ, hξ, hmvt⟩ := zpow_neg_sub_mvt (j := k + 1) hxpos hh0
    have hξ_lo : B ≤ ξ := le_trans hx.1 hξ.1.le
    have hξ_hi : ξ ≤ 3 * B := by linarith [hξ.2, hx.2]
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hBpos hξ_lo
    have hdiff_eq : (x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)) =
        -(((k + 1 : ℕ) : ℝ) * h * ξ ^ (-((k + 2 : ℕ) : ℤ))) := by linarith
    have habs : |-(t / (2 * Real.pi)) * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ((x + h) ^ (-((k + 1 : ℕ) : ℤ)) - x ^ (-((k + 1 : ℕ) : ℤ)))| =
        ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2) := by
      rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < t / (2 * Real.pi)),
        abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), abs_neg,
        abs_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) * h * ξ ^ (-((k + 2 : ℕ) : ℤ))),
        zpow_neg, zpow_natCast, Nat.factorial_succ]
      push_cast
      ring
    have hscale_eq : t * h / (2 * Real.pi * B ^ 2) * B ^ (1 - ((k + 1 : ℕ) : ℤ)) =
        (t * h / (2 * Real.pi)) / B ^ (k + 2) := by
      rw [show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = 2 + (-((k + 2 : ℕ) : ℤ)) by omega,
        zpow_add₀ hBpos.ne', zpow_two, zpow_neg, zpow_natCast]
      field_simp [Real.pi_ne_zero, hBpos.ne']
    rw [habs, hscale_eq]
    constructor
    · calc (((k + 1).factorial : ℝ) / (3 : ℝ) ^ (k + 1 + 1)) *
            (t * h / (2 * Real.pi) / B ^ (k + 2))
          = ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / (3 * B) ^ (k + 2) := by
            rw [mul_pow]; ring
        _ ≤ ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos _)
              (pow_le_pow_left₀ hξ_pos.le hξ_hi (k + 2))
    · calc ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / ξ ^ (k + 2)
          ≤ ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi)) / B ^ (k + 2) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hBpos _)
              (pow_le_pow_left₀ hBpos.le hξ_lo (k + 2))
        _ = ((k + 1).factorial : ℝ) * (t * h / (2 * Real.pi) / B ^ (k + 2)) := by ring

/-! ### Harmonic, logarithmic, Abel summation, and dyadic helpers -/

private lemma sum_inv_Icc_le_one_add_log (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (1 / (d : ℝ)) ≤ 1 + Real.log (max (m : ℝ) 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hmax1 : max (k : ℝ) 1 = k := max_eq_left (by exact_mod_cast hk1)
      have hmax2 : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
        exact max_eq_left (by linarith)
      rw [hmax1] at ih
      rw [hmax2]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos
          (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / (k : ℝ))
        refine (le_of_eq ?_).trans h1
        field_simp
        ring
      push_cast
      linarith

private lemma one_add_log_le_three_mul_rpow_third {t : ℝ} (ht : 1 ≤ t) :
    1 + Real.log t ≤ 3 * t ^ (1 / 3 : ℝ) := by
  have htpos : 0 < t := by linarith
  set u : ℝ := t ^ (1 / 3 : ℝ)
  have hupos : 0 < u := Real.rpow_pos_of_pos htpos _
  have hu3 : u ^ (3 : ℕ) = t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
    norm_num
  have hlog : Real.log t = 3 * Real.log u := by
    rw [← hu3, Real.log_pow]
    norm_num
  have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  linarith

private lemma norm_sum_Ioc_abel_antitone {M K : ℕ} {a : ℕ → ℝ} {b : ℕ → ℂ} {B : ℝ}
    (ha_nn : ∀ n ∈ Finset.Ioc M K, 0 ≤ a n)
    (ha_anti : ∀ n ∈ Finset.Ico (M + 1) K, a (n + 1) ≤ a n)
    (hS : ∀ j ∈ Finset.Ioc M K, ‖∑ n ∈ Finset.Ioc M j, b n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M K, (a n : ℂ) * b n‖ ≤
      if M < K then a (M + 1) * B else 0 := by
  split_ifs with hMK
  · let S : ℕ → ℂ := fun j ↦ ∑ n ∈ Finset.Ioc M j, b n
    have hid : ∀ J : ℕ, M < J →
        ∑ n ∈ Finset.Ioc M J, (a n : ℂ) * b n =
          (a J : ℂ) * S J +
            ∑ n ∈ Finset.Ico (M + 1) J, ((a n - a (n + 1) : ℝ) : ℂ) * S n := by
      intro J hMJ
      induction J with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMJ) with rfl | hMr
        · simp [S]
        · have hIoc : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hIco : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hSsucc : S (r + 1) = S r + b (r + 1) := by
            dsimp [S]
            rw [hIoc, Finset.sum_insert (by simp)]
            ring
          rw [hIoc, Finset.sum_insert (by simp), ih hMr, hIco, Finset.sum_insert (by simp),
            hSsucc]
          push_cast
          ring
    have htele : ∀ J : ℕ, M < J →
        a J + ∑ n ∈ Finset.Ico (M + 1) J, (a n - a (n + 1)) = a (M + 1) := by
      intro J hMJ
      induction J with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMJ) with rfl | hMr
        · simp
        · have hIco : Finset.Ico (M + 1) (r + 1) = insert r (Finset.Ico (M + 1) r) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          linarith [ih hMr]
    rw [hid K hMK]
    have h1 := norm_add_le ((a K : ℂ) * S K)
      (∑ n ∈ Finset.Ico (M + 1) K, ((a n - a (n + 1) : ℝ) : ℂ) * S n)
    have h2 : ‖(a K : ℂ) * S K‖ ≤ a K * B := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (ha_nn K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))]
      exact mul_le_mul_of_nonneg_left (hS K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))
        (ha_nn K (Finset.mem_Ioc.mpr ⟨hMK, le_rfl⟩))
    have h3 : ‖∑ n ∈ Finset.Ico (M + 1) K, ((a n - a (n + 1) : ℝ) : ℂ) * S n‖ ≤
        (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by
      calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) K, ‖((a n - a (n + 1) : ℝ) : ℂ) * S n‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1)) * B := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hdiff_nn : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (ha_anti n hn)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
              rw [Finset.mem_Ico] at hn
              exact mul_le_mul_of_nonneg_left
                (hS n (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)) hdiff_nn
        _ = (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by rw [← Finset.sum_mul]
    calc _ ≤ a K * B + (∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by linarith
      _ = (a K + ∑ n ∈ Finset.Ico (M + 1) K, (a n - a (n + 1))) * B := by ring
      _ = a (M + 1) * B := by rw [htele K hMK]
  · rw [Finset.Ioc_eq_empty hMK, Finset.sum_empty, norm_zero]

private lemma sum_Ioc_dyadic_partition (N : ℕ) (f : ℕ → ℂ) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m,
      ∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N), f n =
      ∑ n ∈ Finset.Ioc (min 1 N) (min (2 ^ m) N), f n
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_Ioc_dyadic_partition N f m]
    have hle1 : min 1 N ≤ min (2 ^ m) N := min_le_min_right N Nat.one_le_two_pow
    have hle2 : min (2 ^ m) N ≤ min (2 ^ (m + 1)) N :=
      min_le_min_right N (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    have hdisj : Disjoint (Finset.Ioc (min 1 N) (min (2 ^ m) N))
        (Finset.Ioc (min (2 ^ m) N) (min (2 ^ (m + 1)) N)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Ioc] at h1 h2
      omega
    have hunion : Finset.Ioc (min 1 N) (min (2 ^ m) N) ∪
        Finset.Ioc (min (2 ^ m) N) (min (2 ^ (m + 1)) N) =
        Finset.Ioc (min 1 N) (min (2 ^ (m + 1)) N) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_union hdisj, hunion]

/-! ### Dyadic exponential-sum bounds -/

/-- Dyadic exponential-sum bound in the van der Corput $(1/2, 1/2)$ range
$t^{2/3} \le M \le t$, $K \le 2M$: there exists a constant $C > 0$ such that
$$\Bigl|\sum_{M < n \le K} n^{-it}\Bigr| \le C\,M^{1/2} t^{1/6}.$$ -/
theorem exists_norm_sum_cpow_neg_I_le_half_half :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → t ^ (2 / 3 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ t → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  let c₁ : ℕ → ℝ := fun j ↦ ((j - 1).factorial : ℝ) / (2 : ℝ) ^ j
  let c₂ : ℕ → ℝ := fun j ↦ ((j - 1).factorial : ℝ)
  set C₀ : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
  have hc1_1 : 0 < c₁ 1 := by dsimp [c₁]; norm_num
  have hc1_2 : 0 < c₁ 2 := by dsimp [c₁]; norm_num
  have hc2_1 : 0 < c₂ 1 := by dsimp [c₂]; norm_num
  have hc2_2 : 0 < c₂ 2 := by dsimp [c₂]; norm_num
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * (1 + 2 * Real.pi), by positivity, fun t M K ht hMlo hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hM1 : (1 : ℝ) ≤ M := (Real.one_le_rpow ht (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans hMlo
  have hMpos : (0 : ℝ) < M := by linarith
  by_cases hMK : M < K
  · set Δ : ℝ := ((K - M : ℕ) : ℝ)
    have hΔ1 : 1 ≤ Δ := by dsimp [Δ]; exact_mod_cast (show 1 ≤ K - M by omega)
    have hΔM : Δ ≤ (M : ℝ) := by dsimp [Δ]; exact_mod_cast (show K - M ≤ M by omega)
    set A : ℝ := t / (2 * Real.pi * (M : ℝ))
    have hApos : 0 < A := by dsimp [A]; positivity
    have hscale := hasSmoothDerivScale_neg_log htpos hM1 hΔM
    have hvdc := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
      hM1 hΔ1 hΔM hApos hscale
    have hfloorB : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
    have hfloorBΔ : ⌊(M : ℝ) + Δ⌋₊ = K := by
      dsimp [Δ]
      rw [← Nat.cast_add, Nat.floor_natCast]
      omega
    rw [hfloorB, hfloorBΔ] at hvdc
    have hsum_eq : ∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∑ n ∈ Finset.Ioc M K, CircleMethod.stdExp (-(t / (2 * Real.pi)) * Real.log n) :=
      Finset.sum_congr rfl fun n hn ↦ cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega) t
    have hAM : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ≤
        (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
      have h1 : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow hApos.le hMpos.le]
        congr 1
        dsimp [A]
        field_simp [hMpos.ne']
      have h2 : (t / (2 * Real.pi)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        exact div_le_self htpos.le (by linarith [Real.pi_gt_three])
      have h3 : t ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
        calc t ^ (1 / 3 : ℝ) = (t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul htpos.le]; norm_num
          _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hMlo (by norm_num)
      have h4 : t ^ (1 / 2 : ℝ) = t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add htpos]; norm_num
      rw [h1]
      exact h2.trans (h4 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
    have hAinv : A⁻¹ ≤ 2 * Real.pi * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) := by
      have hinv : A⁻¹ = 2 * Real.pi * ((M : ℝ) / t) := by
        dsimp [A]
        field_simp [Real.pi_ne_zero, htpos.ne', hMpos.ne']
      have hMt : (M : ℝ) / t ≤ 1 := (div_le_one htpos).mpr hMhi
      have hge1 : 1 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 (by norm_num))
          (Real.one_le_rpow ht (by norm_num))
      rw [hinv]
      exact mul_le_mul_of_nonneg_left (hMt.trans hge1) (by positivity)
    rw [hsum_eq]
    calc _ ≤ C₀ * (A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) + A⁻¹) := hvdc
      _ ≤ C₀ * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) +
            2 * Real.pi * ((M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hAM hAinv) hC₀_pos.le
      _ = C₀ * (1 + 2 * Real.pi) * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
  · rw [Finset.Ioc_eq_empty hMK, Finset.sum_empty, norm_zero]
    positivity

private lemma weyl_third_two_thirds_large {t : ℝ} {M K : ℕ} (ht : 1000 ≤ t)
    (hMlo : t ^ (1 / 3 : ℝ) ≤ (M : ℝ)) (hMhi : (M : ℝ) ≤ t ^ (2 / 3 : ℝ)) (hK2M : K ≤ 2 * M) :
    let d₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)
    let d₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
    let C₀ : ℝ := (18 * d₂ 2 + 112 * d₂ 1) / Real.sqrt (d₁ 2) + 1 / d₁ 1 + 3
    ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      (2 + 8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
  intro d₁ d₂ C₀
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have h10_le_t3 : (10 : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ = (1000 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ t ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) ht (by norm_num)
  have hM10 : (10 : ℝ) ≤ M := h10_le_t3.trans hMlo
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hC₀_pos : 0 < C₀ := by
    have : 0 < d₁ 1 := by dsimp [d₁]; norm_num
    have : 0 < d₁ 2 := by dsimp [d₁]; norm_num
    have : 0 < d₂ 1 := by dsimp [d₂]; norm_num
    have : 0 < d₂ 2 := by dsimp [d₂]; norm_num
    dsimp [C₀]; positivity
  set H : ℕ := ⌊(M : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊ + 1
  have hMt3_ge1 : 1 ≤ (M : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr hMlo
  have hH_gt : (M : ℝ) * t ^ (-(1 / 3 : ℝ)) < (H : ℝ) := by
    dsimp [H]; push_cast; exact Nat.lt_floor_add_one _
  have hH_le : (H : ℝ) ≤ 2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
    have hfl : (⌊(M : ℝ) * t ^ (-(1 / 3 : ℝ))⌋₊ : ℝ) ≤ (M : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
      Nat.floor_le (by positivity)
    dsimp [H]; push_cast; linarith
  have hH_le_M : (H : ℝ) ≤ (M : ℝ) := by
    have htinv : t ^ (-(1 / 3 : ℝ)) ≤ 1 / 10 := by
      rw [Real.rpow_neg htpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10_le_t3
    have h1 : 2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ)) ≤ 2 * (M : ℝ) * (1 / 10) :=
      mul_le_mul_of_nonneg_left htinv (by positivity)
    linarith
  have hH1 : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hM_div_H : (M : ℝ) / H ≤ t ^ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ hHpos]
    have h1 : (M : ℝ) = ((M : ℝ) * t ^ (-(1 / 3 : ℝ))) * t ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add htpos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [h1, mul_comm (t ^ (1 / 3 : ℝ)) (H : ℝ)]
    exact mul_le_mul_of_nonneg_right hH_gt.le (by positivity)
  let ξ : ℕ → ℂ := fun n ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M) (M₂ := K) (H := H) (ξ := ξ) hH1
  have hKM_le_M : ((K - M : ℕ) : ℝ) ≤ M := by exact_mod_cast (show K - M ≤ M by omega)
  have hpref : (((K - M : ℕ) + H : ℝ) / H) ≤ 2 * (M : ℝ) / H :=
    div_le_div_of_nonneg_right (by linarith) hHpos.le
  have hdiag : ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 ≤ M := by
    have hterm : ∀ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 = 1 := fun m hm ↦ by
      dsimp [ξ]
      rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hm; omega), CircleMethod.norm_stdExp,
        one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact hKM_le_M
  have hinner : ∀ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
        C₀ * ((t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
          2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have hh_le_H : (h : ℝ) ≤ H := by exact_mod_cast hh.2.le
    have hh_le_M : (h : ℝ) ≤ M := hh_le_H.trans hH_le_M
    have hwt_nn : 0 ≤ 1 - (h : ℝ) / H := sub_nonneg.mpr ((div_le_one hHpos).mpr hh_le_H)
    have hwt_le : 1 - (h : ℝ) / H ≤ 1 := by linarith [div_nonneg hh_pos.le hHpos.le]
    have hre_le : (1 - (h : ℝ) / H) *
        (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
        ‖∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)‖ :=
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hwt_nn).trans
        (mul_le_of_le_one_left (norm_nonneg _) hwt_le)
    refine hre_le.trans ?_
    by_cases hMKh : M < K - h
    · set Δ : ℝ := ((K - h - M : ℕ) : ℝ)
      have hΔ1 : 1 ≤ Δ := by dsimp [Δ]; exact_mod_cast (show 1 ≤ K - h - M by omega)
      have hΔM : Δ ≤ M := by dsimp [Δ]; exact_mod_cast (show K - h - M ≤ M by omega)
      set A : ℝ := t * (h : ℝ) / (2 * Real.pi * (M : ℝ) ^ 2)
      have hApos : 0 < A := by dsimp [A]; positivity
      have hscale := hasSmoothDerivScale_neg_log_diff htpos hM1 hΔM hh_pos hh_le_M
      have hhh := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
        hM1 hΔ1 hΔM hApos hscale
      have hfl1 : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
      have hfl2 : ⌊(M : ℝ) + Δ⌋₊ = K - h := by
        dsimp [Δ]; rw [← Nat.cast_add, Nat.floor_natCast]; omega
      rw [hfl1, hfl2] at hhh
      have hsum_eq : ∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m) =
          ∑ m ∈ Finset.Ioc M (K - h),
            CircleMethod.stdExp (-(t / (2 * Real.pi)) * (Real.log ((m : ℝ) + (h : ℝ)) -
              Real.log (m : ℝ))) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Ioc] at hm
        dsimp [ξ]
        rw [cpow_neg_I_eq_stdExp (by omega), cpow_neg_I_eq_stdExp (by omega),
          ← Complex.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
        congr 1; push_cast; ring
      have hAM_le : A ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ≤
          (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow hApos.le hMpos.le]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have heq : A * (M : ℝ) = (t * (h : ℝ) / (M : ℝ)) / (2 * Real.pi) := by
          dsimp [A]; field_simp [Real.pi_ne_zero, hMpos.ne']
        rw [heq]
        calc (t * (h : ℝ) / (M : ℝ)) / (2 * Real.pi)
            ≤ t * (h : ℝ) / (M : ℝ) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
          _ ≤ t * (H : ℝ) / (M : ℝ) := by gcongr
      have hAinv_eq : A⁻¹ = 2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ)) := by
        dsimp [A]; field_simp [Real.pi_ne_zero, htpos.ne', hMpos.ne', hh_pos.ne']
      rw [hsum_eq]
      exact hhh.trans (mul_le_mul_of_nonneg_left (by rw [hAinv_eq]; linarith) hC₀_pos.le)
    · rw [Finset.Ioc_eq_empty hMKh, Finset.sum_empty, norm_zero]
      positivity
  have hsum_inner : ∑ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
      C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
        2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) := by
    have h1 : ∑ h ∈ Finset.Ico 1 H, (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤
        (H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
    have h2 : ∑ h ∈ Finset.Ico 1 H, (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) ≤
        2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t) := by
      have hIco_eq : Finset.Ico 1 H = Finset.Icc 1 (H - 1) := by
        ext h; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco_eq, show ∑ h ∈ Finset.Icc 1 (H - 1), (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) =
          2 * Real.pi * (M : ℝ) ^ 2 / t * ∑ h ∈ Finset.Icc 1 (H - 1), (1 / (h : ℝ)) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ by ring]
      refine mul_le_mul_of_nonneg_left
        ((sum_inv_Icc_le_one_add_log (H - 1)).trans ?_) (by positivity)
      have hHt : max ((H - 1 : ℕ) : ℝ) 1 ≤ t := by
        have hM_le_t : (M : ℝ) ≤ t := hMhi.trans
          ((Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one t))
        exact max_le (((by exact_mod_cast Nat.sub_le H 1 : ((H - 1 : ℕ) : ℝ) ≤ H).trans
          hH_le_M).trans hM_le_t) ht1
      linarith [Real.log_le_log (by positivity) hHt]
    calc _ ≤ ∑ h ∈ Finset.Ico 1 H,
            C₀ * ((t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ))) := Finset.sum_le_sum hinner
      _ = C₀ * ((∑ h ∈ Finset.Ico 1 H, (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) +
            ∑ h ∈ Finset.Ico 1 H, (2 * Real.pi * (M : ℝ) ^ 2 / (t * (h : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀_pos.le
  have hterm_diag : (((K - M : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 ≤
      2 * (M : ℝ) * t ^ (1 / 3 : ℝ) :=
    calc _ ≤ (2 * (M : ℝ) / H) * (M : ℝ) :=
          mul_le_mul hpref hdiag (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = 2 * (M : ℝ) * ((M : ℝ) / H) := by ring
      _ ≤ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hM_div_H (by positivity)
  have hterm_off1 : (4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) ≤
      8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hcancel : (4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) =
        4 * (M : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
      field_simp [hHpos.ne']
    have hrad : (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 3 : ℝ) := by
      have h1 : t * (H : ℝ) / (M : ℝ) ≤ 2 * t ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ hMpos]
        calc t * (H : ℝ) ≤ t * (2 * (M : ℝ) * t ^ (-(1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hH_le htpos.le
          _ = 2 * (t * t ^ (-(1 / 3 : ℝ))) * (M : ℝ) := by ring
          _ = 2 * t ^ (2 / 3 : ℝ) * (M : ℝ) := by
              conv_lhs => rw [show t * t ^ (-(1 / 3 : ℝ)) = t ^ (2 / 3 : ℝ) by
                conv_lhs => lhs; rw [← Real.rpow_one t]
                rw [← Real.rpow_add htpos]; norm_num]
      calc (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (2 * t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le]; norm_num
        _ ≤ 2 * t ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right
            (by calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2) (by positivity)
    rw [hcancel]
    calc 4 * (M : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)
        ≤ 4 * (M : ℝ) * (2 * t ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = 8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hterm_off2 : (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) ≤
      24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hMt : (M : ℝ) / t ≤ t ^ (-(1 / 3 : ℝ)) := by
      rw [div_le_iff₀ htpos, ← Real.rpow_add_one htpos.ne',
        show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
      exact hMhi
    have hprod : ((M : ℝ) / H) * ((M : ℝ) / t) ≤ 1 := by
      calc ((M : ℝ) / H) * ((M : ℝ) / t) ≤ t ^ (1 / 3 : ℝ) * t ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul hM_div_H hMt (by positivity) (by positivity)
        _ = 1 := by rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero]
    calc (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))
        = 8 * Real.pi * (M : ℝ) * (((M : ℝ) / H) * ((M : ℝ) / t)) * (1 + Real.log t) := by ring
      _ ≤ 8 * Real.pi * (M : ℝ) * 1 * (3 * t ^ (1 / 3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity))
            (one_add_log_le_three_mul_rpow_third ht1)
            (by linarith [Real.log_nonneg ht1]) (by positivity)
      _ = 24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hpref2 : 2 * ((K - M : ℕ) + H : ℝ) / H ≤ 4 * (M : ℝ) / H :=
    div_le_div_of_nonneg_right (by linarith) hHpos.le
  have hsum_nn : 0 ≤ C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
      2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t)) := by
    have : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg ht1]
    positivity
  have hoff_comb : (2 * ((K - M : ℕ) + H : ℝ) / H) *
      ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re ≤
      (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    calc _ ≤ (2 * ((K - M : ℕ) + H : ℝ) / H) *
            (C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          mul_le_mul_of_nonneg_left hsum_inner (by positivity)
      _ ≤ (4 * (M : ℝ) / H) *
            (C₀ * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
              2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) :=
          mul_le_mul_of_nonneg_right hpref2 hsum_nn
      _ = C₀ * ((4 * (M : ℝ) / H) * ((H : ℝ) * (t * (H : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ)) +
            (4 * (M : ℝ) / H) * (2 * Real.pi * (M : ℝ) ^ 2 / t * (1 + Real.log t))) := by ring
      _ ≤ C₀ * (8 * (M : ℝ) * t ^ (1 / 3 : ℝ) + 24 * Real.pi * (M : ℝ) * t ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm_off1 hterm_off2) hC₀_pos.le
      _ = (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  calc ‖∑ n ∈ Finset.Ioc M K, ξ n‖ ^ 2
      ≤ (((K - M : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M K, ‖ξ m‖ ^ 2 +
          (2 * ((K - M : ℕ) + H : ℝ) / H) *
            ∑ h ∈ Finset.Ico 1 H,
              (1 - (h : ℝ) / H) * (∑ m ∈ Finset.Ioc M (K - h), ξ (m + h) * star (ξ m)).re := hvdc
    _ ≤ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) +
          (8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) :=
        add_le_add hterm_diag hoff_comb
    _ = (2 + 8 * C₀ + 24 * Real.pi * C₀) * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring

/-- Dyadic exponential-sum bound in the Weyl differencing range $t^{1/3} \le M \le t^{2/3}$,
$K \le 2M$: there exists a constant $C > 0$ such that
$$\Bigl|\sum_{M < n \le K} n^{-it}\Bigr| \le C\,M^{1/2} t^{1/6}.$$ -/
theorem exists_norm_sum_cpow_neg_I_le_third_two_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → t ^ (1 / 3 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ t ^ (2 / 3 : ℝ) → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  let d₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)
  let d₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
  set C₀ : ℝ := (18 * d₂ 2 + 112 * d₂ 1) / Real.sqrt (d₁ 2) + 1 / d₁ 1 + 3
  have hC₀_pos : 0 < C₀ := by
    have : 0 < d₁ 1 := by dsimp [d₁]; norm_num
    have : 0 < d₁ 2 := by dsimp [d₁]; norm_num
    have : 0 < d₂ 1 := by dsimp [d₂]; norm_num
    have : 0 < d₂ 2 := by dsimp [d₂]; norm_num
    dsimp [C₀]; positivity
  set C : ℝ := max 10 (Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀))
  refine ⟨C, by positivity, fun t M K ht hMlo hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hMlo
  by_cases ht1000 : 1000 ≤ t
  · have hsq := weyl_third_two_thirds_large ht1000 hMlo hMhi hK2M
    refine le_of_sq_le_sq ?_ (by positivity)
    have hrhs_sq : (C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) ^ 2 =
        C ^ 2 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hMpos.le, ← Real.rpow_natCast (t ^ (1 / 6 : ℝ)),
        ← Real.rpow_mul htpos.le]
      norm_num
    have hCsq : 2 + 8 * C₀ + 24 * Real.pi * C₀ ≤ C ^ 2 := by
      have hle : Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀) ≤ C := le_max_right _ _
      calc 2 + 8 * C₀ + 24 * Real.pi * C₀
          = (Real.sqrt (2 + 8 * C₀ + 24 * Real.pi * C₀)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [hrhs_sq]
    exact hsq.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCsq hMpos.le) (by positivity))
  · push Not at ht1000
    have htriv : ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
        _ = ((K - M : ℕ) : ℝ) := by
            have h1 : ∀ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 :=
              fun n hn ↦ by
                rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega),
                  CircleMethod.norm_stdExp]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        _ ≤ (M : ℝ) := by exact_mod_cast (show K - M ≤ M by omega)
    have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hMpos.le hMhi (by norm_num)
        _ = t ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
    have ht6 : t ^ (1 / 6 : ℝ) ≤ 10 := by
      calc t ^ (1 / 6 : ℝ) ≤ ((10 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow htpos.le (by linarith) (by norm_num)
        _ = 10 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hM_split : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hMpos]; norm_num
    have ht3_split : t ^ (1 / 3 : ℝ) = t ^ (1 / 6 : ℝ) * t ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add htpos]; norm_num
    calc ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
        ≤ (M : ℝ) := htriv
      _ = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := hM_split
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (t ^ (1 / 6 : ℝ) * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hMhalf.trans_eq ht3_split) (by positivity)
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (10 * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht6 (by positivity)) (by positivity)
      _ = 10 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
      _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (by positivity)

/-! ### Critical-line partial-sum bound -/

private lemma exists_norm_sum_cpow_neg_I_le_dyadic :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (M K : ℕ),
      1 ≤ t → 1 ≤ M → (M : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) → K ≤ 2 * M →
        ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  obtain ⟨C₁, hC₁, hthird⟩ := exists_norm_sum_cpow_neg_I_le_third_two_thirds
  obtain ⟨C₂, hC₂, hhalf⟩ := exists_norm_sum_cpow_neg_I_le_half_half
  set C : ℝ := max (max C₁ C₂) 48
  refine ⟨C, by positivity, fun t M K ht hM1 hMhi hK2M ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hC1 : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have hC48 : (48 : ℝ) ≤ C := le_max_right _ _
  by_cases h1 : (M : ℝ) ≤ t ^ (1 / 3 : ℝ)
  · have htriv : ‖∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ (M : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
        _ = ((K - M : ℕ) : ℝ) := by
            have hterm : ∀ n ∈ Finset.Ioc M K, ‖(n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 :=
              fun n hn ↦ by
                rw [cpow_neg_I_eq_stdExp (by rw [Finset.mem_Ioc] at hn; omega),
                  CircleMethod.norm_stdExp]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        _ ≤ (M : ℝ) := by exact_mod_cast (show K - M ≤ M by omega)
    have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hMpos.le h1 (by norm_num)
        _ = t ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
    calc _ ≤ (M : ℝ) := htriv
      _ = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hMpos]; norm_num
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hMhalf (by positivity)
      _ = 1 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
      _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
  · push Not at h1
    by_cases h2 : (M : ℝ) ≤ t ^ (2 / 3 : ℝ)
    · exact (hthird t M K ht h1.le h2 hK2M).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity))
          (by positivity))
    · push Not at h2
      by_cases h3 : (M : ℝ) ≤ t
      · exact (hhalf t M K ht h2.le h3 hK2M).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity))
            (by positivity))
      · push Not at h3
        have hIoc_eq : Finset.Ioc M K = Finset.Icc (M + 1) K := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hIoc_eq]
        have hkl := norm_sum_cpow_neg_I_le_large ht h3.le hK2M
        have hMhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (3 / 5 : ℝ) := by
          calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * t ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hMpos.le hMhi (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (3 / 5 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le]; norm_num
            _ ≤ 2 * t ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right
                (by calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2) (by positivity)
        have hdiv : (M : ℝ) ^ (1 / 2 : ℝ) / t ≤ 2 * t ^ (1 / 6 : ℝ) := by
          rw [div_le_iff₀ htpos]
          calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (3 / 5 : ℝ) := hMhalf
            _ ≤ 2 * t ^ (7 / 6 : ℝ) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (by norm_num)
            _ = 2 * t ^ (1 / 6 : ℝ) * t := by
                rw [mul_assoc, ← Real.rpow_add_one htpos.ne']; norm_num
        calc _ ≤ 24 * (M : ℝ) / t := hkl
          _ = 24 * (M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ (1 / 2 : ℝ) / t) := by
              have : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = M := by
                rw [← Real.rpow_add hMpos]; norm_num
              rw [mul_div_assoc', mul_assoc, this]
          _ ≤ 24 * (M : ℝ) ^ (1 / 2 : ℝ) * (2 * t ^ (1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 48 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
          _ ≤ C * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC48 (by positivity))
                (by positivity)

/-- Weighted Dirichlet partial-sum bound on the critical line: there exists a constant $C > 0$
such that for all $t \ge 1$ and $N \in \mathbb{N}$ with $N \le 2 t^{6/5}$,
$$\Bigl|\sum_{1 \le n \le N} n^{-1/2 - it}\Bigr| \le C\,t^{1/6} \log(t + 2).$$ -/
theorem exists_norm_sum_cpow_neg_half_sub_I_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (N : ℕ),
      1 ≤ t → (N : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) →
        ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
  obtain ⟨Cd, hCd, hdyad⟩ := exists_norm_sum_cpow_neg_I_le_dyadic
  refine ⟨2 + 7 * Cd, by positivity, fun t N ht hN ↦ ?_⟩
  have htpos : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogt2 : (1 / 2 : ℝ) ≤ Real.log (t + 2) :=
    hlog2.le.trans (Real.log_le_log (by norm_num) (by linarith))
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Finset.Icc_eq_empty_of_lt (by norm_num), Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (by linarith)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one]
  have hterm1 : ‖(1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = 1 := by simp
  set L : ℕ := Nat.log 2 N + 1
  have hpart : ∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range L,
        ∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
          (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h := (sum_Ioc_dyadic_partition N
      (fun n ↦ (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) L).symm
    rwa [min_eq_left hN1, min_eq_right (Nat.lt_pow_succ_log_self (by norm_num) N).le] at h
  have hblock : ∀ k ∈ Finset.range L,
      ‖∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
          (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        Cd * t ^ (1 / 6 : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : 2 ^ k ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ hk)).trans
        (Nat.pow_log_le_self 2 hN0)
    rw [min_eq_left hk_le]
    set M : ℕ := 2 ^ k
    set K : ℕ := min (2 ^ (k + 1)) N
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hMhi : (M : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) :=
      (by exact_mod_cast hk_le : (M : ℝ) ≤ N).trans hN
    have hK2M : K ≤ 2 * M := (min_le_left _ _).trans_eq (by dsimp [M]; ring)
    have hrew : ∑ n ∈ Finset.Ioc M K, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Ioc M K,
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) :=
      Finset.sum_congr rfl fun n hn ↦
        cpow_neg_half_sub_I_eq (by rw [Finset.mem_Ioc] at hn; omega) t
    rw [hrew]
    have habel := norm_sum_Ioc_abel_antitone (M := M) (K := K)
      (a := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
      (b := fun n ↦ (n : ℂ) ^ (-(Complex.I * (t : ℂ))))
      (B := Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))
      (fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn ↦ Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr (by rw [Finset.mem_Ico] at hn; omega))
        (by exact_mod_cast Nat.le_succ n) (by norm_num))
      (fun j hj ↦ hdyad t M j ht hM1 hMhi ((Finset.mem_Ioc.mp hj).2.trans hK2M))
    refine habel.trans ?_
    split_ifs
    · have hle_M : ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hMpos (by exact_mod_cast Nat.le_succ M) (by norm_num)
      calc ((M + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))
          ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Cd * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_M (by positivity)
        _ = Cd * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) := by ring
        _ = Cd * t ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero, mul_one]
    · positivity
  have hL_le : (L : ℝ) ≤ 7 * Real.log (t + 2) := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ 2 * t ^ (6 / 5 : ℝ) :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hN0 : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ N).trans hN
    have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log 2 + (6 / 5 : ℝ) * Real.log t := by
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_rpow htpos] at h
      exact h
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ 1 + (6 / 5 : ℝ) * (Real.log t / Real.log 2) := by
      have h := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mpr hlog_pow
      have heq : (Real.log 2 + (6 / 5 : ℝ) * Real.log t) / Real.log 2 =
          1 + (6 / 5 : ℝ) * (Real.log t / Real.log 2) := by
        field_simp [show Real.log 2 ≠ 0 by linarith]
      linarith
    have hlogt_div : Real.log t / Real.log 2 ≤ 2 * Real.log (t + 2) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      have h1 : Real.log t ≤ Real.log (t + 2) := Real.log_le_log htpos (by linarith)
      have h2 : 1 ≤ 2 * Real.log 2 := by linarith
      nlinarith [Real.log_nonneg ht]
    dsimp [L]; push_cast
    linarith
  have hsum_Ioc : ‖∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    rw [hpart]
    calc _ ≤ ∑ k ∈ Finset.range L,
            ‖∑ n ∈ Finset.Ioc (min (2 ^ k) N) (min (2 ^ (k + 1)) N),
              (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range L, Cd * t ^ (1 / 6 : ℝ) := Finset.sum_le_sum hblock
      _ = (L : ℝ) * (Cd * t ^ (1 / 6 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (7 * Real.log (t + 2)) * (Cd * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by ring
  have h1_le : 1 ≤ 2 * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have ht16 : 1 ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow ht (by norm_num)
    nlinarith
  calc ‖(1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
          ∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 1 + 7 * Cd * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
        linarith [norm_add_le ((1 : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))
          (∑ n ∈ Finset.Ioc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))),
          hterm1, hsum_Ioc]
    _ ≤ (2 + 7 * Cd) * t ^ (1 / 6 : ℝ) * Real.log (t + 2) := by linarith

/-! ### Weyl subconvexity bound on the critical line -/

private lemma norm_riemannZeta_half_large {C₃ : ℝ} (hC₃ : 0 < C₃)
    (hpart : ∀ (t : ℝ) (N : ℕ), 1 ≤ t → (N : ℝ) ≤ 2 * t ^ (6 / 5 : ℝ) →
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C₃ * t ^ (1 / 6 : ℝ) * Real.log (t + 2))
    {t : ℝ} (ht : 1 ≤ t) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (C₃ + 12) * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
  have htpos : 0 < t := by linarith
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = 1 / 2 := by dsimp [s]; simp
  have hsim : s.im = t := by dsimp [s]; simp
  have hsre_pos : 0 < s.re := by linarith
  have hsne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp [hsre] at this
  set N : ℕ := ⌊t ^ (6 / 5 : ℝ)⌋₊
  have hN1 : 1 ≤ N :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow ht (by norm_num))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN1R : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_le : (N : ℝ) ≤ t ^ (6 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hN_ge : (1 / 2 : ℝ) * t ^ (6 / 5 : ℝ) ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (t ^ (6 / 5 : ℝ))
    dsimp [N] at hN1R ⊢
    linarith
  have ht_le_2N : t ≤ 2 * (N : ℝ) := by
    have h1 : t ≤ t ^ (6 / 5 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    linarith
  have hnorm_s_add : ∀ k : ℕ, ‖s + (k : ℂ)‖ ≤ ((k : ℝ) + 2) * t := fun k ↦ by
    have h1 : ‖s‖ ≤ 2 * t := by
      have := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg htpos.le,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
      linarith
    have h2 := norm_add_le s (k : ℂ)
    rw [Complex.norm_natCast] at h2
    nlinarith
  have hnorm_s0 : ‖s‖ ≤ 2 * t := by simpa using hnorm_s_add 0
  have hnorm_sub1 : t ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, hsim, abs_of_nonneg htpos.le] at this
    exact this
  have hcpow_norm : ∀ w : ℂ, ‖(N : ℂ) ^ w‖ = (N : ℝ) ^ w.re := fun w ↦ by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
  have hT1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have h1 := hpart t N ht (by linarith)
    have ht_mono : t ^ (1 / 6 : ℝ) ≤ (t + 2) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow htpos.le (by linarith) (by norm_num)
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht_mono hC₃.le) hlog_nn)
  have hT2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, hcpow_norm, show (1 - s).re = 1 / 2 by simp [hsre]; norm_num]
    refine (div_le_one (lt_of_lt_of_le htpos hnorm_sub1)).mpr ?_
    calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (6 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hNpos.le hN_le (by norm_num)
      _ = t ^ (3 / 5 : ℝ) := by rw [← Real.rpow_mul htpos.le]; norm_num
      _ ≤ t := by
          conv_rhs => rw [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ ≤ ‖s - 1‖ := hnorm_sub1
  have hT3 : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [norm_mul, hcpow_norm, show (-s).re = -(1 / 2 : ℝ) by simp [hsre],
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hle : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hN1R (by norm_num)).trans_eq (Real.one_rpow _)
    linarith
  have hT4 : ‖(s / 12) * (N : ℂ) ^ (-s - 1)‖ ≤ 1 := by
    rw [norm_mul, norm_div, hcpow_norm, show (-s - 1).re = -(3 / 2 : ℝ) by simp [hsre]; norm_num,
      show ‖(12 : ℂ)‖ = 12 by norm_num]
    have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    calc ‖s‖ / 12 * (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 * t) / 12 * (N : ℝ)⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_right hnorm_s0 (by norm_num)) hpow (by positivity)
            (by positivity)
      _ = t / (6 * (N : ℝ)) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hT5 : ‖(s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, hcpow_norm,
      show (-s - 3).re = -(7 / 2 : ℝ) by simp [hsre]; norm_num,
      show ‖(720 : ℂ)‖ = 720 by norm_num]
    have hpow : (N : ℝ) ^ (-(7 / 2 : ℝ)) ≤ ((N : ℝ) ^ (3 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 24 * t ^ (3 : ℕ) := by
      have h1 : ‖s + 1‖ ≤ 3 * t := by have := hnorm_s_add 1; norm_num at this; linarith
      have h2 : ‖s + 2‖ ≤ 4 * t := by have := hnorm_s_add 2; norm_num at this; linarith
      have h12 : ‖s‖ * ‖s + 1‖ ≤ (2 * t) * (3 * t) :=
        mul_le_mul hnorm_s0 h1 (norm_nonneg _) (by positivity)
      calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ ((2 * t) * (3 * t)) * (4 * t) :=
            mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
        _ = 24 * t ^ (3 : ℕ) := by ring
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 720 * (N : ℝ) ^ (-(7 / 2 : ℝ))
        ≤ (24 * t ^ (3 : ℕ)) / 720 * ((N : ℝ) ^ (3 : ℕ))⁻¹ :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (by norm_num)) hpow (by positivity)
            (by positivity)
      _ = t ^ (3 : ℕ) / (30 * (N : ℝ) ^ (3 : ℕ)) := by ring
      _ ≤ 1 := by
          refine (div_le_one (by positivity)).mpr ?_
          have ht3 : t ^ (3 : ℕ) ≤ (2 * (N : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ htpos.le ht_le_2N 3
          have : (2 * (N : ℝ)) ^ (3 : ℕ) = 8 * (N : ℝ) ^ (3 : ℕ) := by ring
          nlinarith [pow_nonneg hNpos.le 3]
  have hT6 : ‖riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s‖ ≤ 2 := by
    have hrem := Nat.ExplicitPrimeAbundancy.norm_riemannZeta_sub_zetaEM3_le hN1 hsre_pos hsne1
    rw [hsre, show (1 / 2 : ℝ) + 4 = 9 / 2 by norm_num] at hrem
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ ≤ 720 * t ^ (5 : ℕ) := by
      have h1 : ‖s + 1‖ ≤ 3 * t := by have := hnorm_s_add 1; norm_num at this; linarith
      have h2 : ‖s + 2‖ ≤ 4 * t := by have := hnorm_s_add 2; norm_num at this; linarith
      have h3 : ‖s + 3‖ ≤ 5 * t := by have := hnorm_s_add 3; norm_num at this; linarith
      have h4 : ‖s + 4‖ ≤ 6 * t := by have := hnorm_s_add 4; norm_num at this; linarith
      have p1 : ‖s‖ * ‖s + 1‖ ≤ (2 * t) * (3 * t) :=
        mul_le_mul hnorm_s0 h1 (norm_nonneg _) (by positivity)
      have p2 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ ((2 * t) * (3 * t)) * (4 * t) :=
        mul_le_mul p1 h2 (norm_nonneg _) (by positivity)
      have p3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ (((2 * t) * (3 * t)) * (4 * t)) * (5 * t) :=
        mul_le_mul p2 h3 (norm_nonneg _) (by positivity)
      calc _ ≤ ((((2 * t) * (3 * t)) * (4 * t)) * (5 * t)) * (6 * t) :=
            mul_le_mul p3 h4 (norm_nonneg _) (by positivity)
        _ = 720 * t ^ (5 : ℕ) := by ring
    have hden : (1 / 32 : ℝ) * t ^ (5 : ℕ) ≤ (N : ℝ) ^ (9 / 2 : ℝ) := by
      have hhalf9 : (1 / 32 : ℝ) ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) := by
        rw [one_div, one_div, Real.inv_rpow zero_le_two,
          show (32 : ℝ)⁻¹ = ((2 : ℝ) ^ (5 : ℝ))⁻¹ by norm_num]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      have ht5 : t ^ (5 : ℕ) ≤ (t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
        exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      calc (1 / 32 : ℝ) * t ^ (5 : ℕ)
          ≤ (1 / 2 : ℝ) ^ (9 / 2 : ℝ) * (t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) :=
            mul_le_mul hhalf9 ht5 (by positivity) (by positivity)
        _ = ((1 / 2 : ℝ) * t ^ (6 / 5 : ℝ)) ^ (9 / 2 : ℝ) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ (N : ℝ) ^ (9 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    refine hrem.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have h18000 : 4000 * (9 / 2 : ℝ) * (N : ℝ) ^ (9 / 2 : ℝ) ≥ 4000 * (9 / 2 : ℝ) *
        ((1 / 32 : ℝ) * t ^ (5 : ℕ)) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    linarith [pow_nonneg htpos.le 5]
  have hEM3_le : ‖Nat.ExplicitPrimeAbundancy.zetaEM3 N s‖ ≤
      C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) + 4 := by
    rw [Nat.ExplicitPrimeAbundancy.zetaEM3_def]
    have e1 := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1))
      ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3))
    have e2 := norm_add_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) ((s / 12) * (N : ℂ) ^ (-s - 1))
    have e3 := norm_sub_le ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1))
      ((1 / 2 : ℂ) * (N : ℂ) ^ (-s))
    have e4 := norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))
    linarith
  have hzeta_le : ‖riemannZeta s‖ ≤ C₃ * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) + 6 := by
    have hsplit : riemannZeta s =
        Nat.ExplicitPrimeAbundancy.zetaEM3 N s +
          (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s) := by ring
    rw [hsplit]
    linarith [norm_add_le (Nat.ExplicitPrimeAbundancy.zetaEM3 N s)
      (riemannZeta s - Nat.ExplicitPrimeAbundancy.zetaEM3 N s)]
  have h6_le : (6 : ℝ) ≤ 12 * (t + 2) ^ (1 / 6 : ℝ) * Real.log (t + 2) := by
    have h1 : 1 ≤ (t + 2) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ Real.log (t + 2) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by linarith))
    nlinarith
  linarith

/-- **Weyl subconvexity bound for the Riemann zeta function on the critical line**
(Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Corollary II.3.7;
Titchmarsh, *The Theory of the Riemann Zeta-Function*, Section 5.5): there exists a constant
$C > 0$ such that for all $t \in \mathbb{R}$,
$$\bigl|\zeta\bigl(\tfrac{1}{2} + it\bigr)\bigr| \le C\,(|t| + 2)^{1/6} \log(|t| + 2).$$ -/
theorem exists_norm_riemannZeta_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨C₃, hC₃, hpart⟩ := exists_norm_sum_cpow_neg_half_sub_I_le
  have hcont : Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  set C : ℝ := max (C₃ + 12) (2 * max M₀ 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ↦ ?_⟩
  have hnonneg : ∀ u : ℝ, 0 ≤ u →
      ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        C * (u + 2) ^ (1 / 6 : ℝ) * Real.log (u + 2) := by
    intro u hu
    by_cases hu1 : 1 ≤ u
    · have hlg := norm_riemannZeta_half_large hC₃ hpart hu1
      have hC_ge : C₃ + 12 ≤ C := le_max_left _ _
      exact hlg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (by positivity)) (Real.log_nonneg (by linarith)))
    · push Not at hu1
      have hbd : ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ max M₀ 1 :=
        (hM₀ u ⟨hu, hu1.le⟩).trans (le_max_left M₀ 1)
      have h1 : 1 ≤ (u + 2) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : (1 / 2 : ℝ) ≤ Real.log (u + 2) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log (by norm_num) (by linarith))
      have hC_ge : 2 * max M₀ 1 ≤ C := le_max_right _ _
      have hM_pos : 0 ≤ max M₀ 1 := by positivity
      calc ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖
          ≤ max M₀ 1 := hbd
        _ = (2 * max M₀ 1) * 1 * (1 / 2 : ℝ) := by ring
        _ ≤ C * (u + 2) ^ (1 / 6 : ℝ) * Real.log (u + 2) :=
            mul_le_mul (mul_le_mul hC_ge h1 zero_le_one hC_pos.le) h2 (by norm_num) (by positivity)
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact hnonneg t ht0
  · rw [abs_of_nonpos ht0]
    have hconj : (1 / 2 : ℂ) + (t : ℂ) * Complex.I =
        starRingEnd ℂ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hconj, riemannZeta_conj, Complex.norm_conj]
    exact hnonneg (-t) (neg_nonneg.mpr ht0)

end RiemannZeta
end WeylSubconvexitySlice

theorem weyl_subconvexity_target :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) :=
  RiemannZeta.exists_norm_riemannZeta_half_le

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H4 :=
  weyl_subconvexity_target
