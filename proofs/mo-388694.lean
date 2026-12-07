import OMAStatements.S_mo_388694

namespace OMA.S_mo_388694_Proof

open OMA.S_mo_388694 Set

/-! ### 1. Basic properties of `M f k` and 1-sided second-order MVT -/

private lemma M_nonneg (f : ℝ → ℝ) (k : ℕ) : 0 ≤ M f k := by
  unfold M
  by_cases h : BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|)
  · exact le_trans (abs_nonneg (iteratedDeriv k f 0)) (le_ciSup h 0)
  · simp [Real.iSup_of_not_bddAbove h]

private lemma abs_iteratedDeriv_le_M (f : ℝ → ℝ) (k : ℕ)
    (hb : BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|)) (x : ℝ) :
    |iteratedDeriv k f x| ≤ M f k :=
  le_ciSup hb x

private lemma M_le_of_forall (f : ℝ → ℝ) (k : ℕ) {B : ℝ}
    (h : ∀ x : ℝ, |iteratedDeriv k f x| ≤ B) :
    M f k ≤ B :=
  ciSup_le h

/-- Second-order Taylor remainder via Cauchy MVT and ordinary MVT:
for `h > 0`, there exists `ξ ∈ (x, x + h)` with `g (x + h) - g x - h * deriv g x = h^2 / 2 * deriv (deriv g) ξ`. -/
private lemma taylor_right {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Ioo x (x + h),
      g (x + h) - g x - h * deriv g x = h ^ 2 / 2 * deriv (deriv g) ξ := by
  let φ : ℝ → ℝ := fun t => g (x + t) - g x - t * deriv g x
  let ψ : ℝ → ℝ := fun t => t ^ 2 / 2
  have hφ : ∀ t ∈ Ioo 0 h, HasDerivAt φ (deriv g (x + t) - deriv g x) t := by
    intro t _
    have h1 : HasDerivAt (fun s => g (x + s)) (deriv g (x + t)) t := by
      have hadd : HasDerivAt (fun s => x + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add x
      simpa [Function.comp_def] using (hg (x + t)).hasDerivAt.comp t hadd
    have h2 : HasDerivAt (fun s => s * deriv g x) (deriv g x) t := by
      simpa using (hasDerivAt_id t).mul_const (deriv g x)
    exact (h1.sub_const (g x)).sub h2
  have hψ : ∀ t ∈ Ioo 0 h, HasDerivAt ψ t t := by
    intro t _
    have := ((hasDerivAt_pow 2 t).div_const 2)
    simpa [ψ] using this
  have hφ_cont : ContinuousOn φ (Icc 0 h) := by
    have hc1 : Continuous (fun t => g (x + t)) := hg.continuous.comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun t => t * deriv g x) := continuous_id.mul continuous_const
    exact ((hc1.sub continuous_const).sub hc2).continuousOn
  have hψ_cont : ContinuousOn ψ (Icc 0 h) :=
    ((continuous_pow 2).div_const 2).continuousOn
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t => deriv g (x + t) - deriv g x)
    hh hφ_cont hφ ψ (fun t => t) hψ_cont hψ
  have hc_pos : 0 < c := hc.1
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hφ0, hψ0, sub_zero, sub_zero] at hcmvt
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g))
    (show x < x + c by linarith)
    hg'.continuous.continuousOn
    (fun t _ => (hg' t).hasDerivAt)
  have hdiff : deriv g (x + c) - deriv g x = c * deriv (deriv g) ξ := by
    have hc_ne : (x + c) - x ≠ 0 := by linarith
    have := (eq_div_iff hc_ne).mp hmvt
    linarith
  rw [hdiff] at hcmvt
  refine ⟨ξ, ⟨hξ.1, lt_trans hξ.2 (by linarith [hc.2])⟩, ?_⟩
  have h1 : c * (g (x + h) - g x - h * deriv g x) = c * (h ^ 2 / 2 * deriv (deriv g) ξ) := by
    change c * φ h = c * (ψ h * deriv (deriv g) ξ)
    linarith
  exact mul_left_cancel₀ (ne_of_gt hc_pos) h1

/-- Left-sided second-order Taylor remainder via `taylor_right` applied to `t ↦ g (-t)`. -/
private lemma taylor_left {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ η ∈ Ioo (x - h) x,
      g (x - h) - g x + h * deriv g x = h ^ 2 / 2 * deriv (deriv g) η := by
  let g₁ : ℝ → ℝ := fun t => g (-t)
  have hg₁_deriv : ∀ t, HasDerivAt g₁ (-deriv g (-t)) t := by
    intro t
    have := (hg (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    simpa [g₁, Function.comp_def] using this
  have hg₁ : Differentiable ℝ g₁ := fun t => (hg₁_deriv t).differentiableAt
  have hdg₁ : deriv g₁ = fun t => -deriv g (-t) := funext fun t => (hg₁_deriv t).deriv
  have hg₁'_deriv : ∀ t, HasDerivAt (deriv g₁) (deriv (deriv g) (-t)) t := by
    intro t
    rw [hdg₁]
    have := ((hg' (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg
    simpa [Pi.neg_def, Function.comp_def] using this
  have hg₁' : Differentiable ℝ (deriv g₁) := fun t => (hg₁'_deriv t).differentiableAt
  have hddg₁ : deriv (deriv g₁) = fun t => deriv (deriv g) (-t) :=
    funext fun t => (hg₁'_deriv t).deriv
  obtain ⟨ξ, hξ, hEq⟩ := taylor_right hg₁ hg₁' (-x) hh
  refine ⟨-ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_⟩
  have h1 : g₁ (-x + h) = g (x - h) := by simp [g₁, sub_eq_add_neg, add_comm]
  have h2 : g₁ (-x) = g x := by simp [g₁]
  have h3 : deriv g₁ (-x) = -deriv g x := by simp [hdg₁]
  have h4 : deriv (deriv g₁) ξ = deriv (deriv g) (-ξ) := by simp [hddg₁]
  rw [h1, h2, h3, h4] at hEq
  linarith

/-- Local 1-sided derivative bound on `[a, a + 1]`: for any `h ∈ (0, 1/2]`,
`|g' t| ≤ (2 / h) * A + (h / 2) * B` for all `t ∈ [a, a + 1]`. -/
private lemma local_deriv_bound {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    {a A B h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hA : ∀ t ∈ Icc a (a + 1), |g t| ≤ A)
    (hB : ∀ t ∈ Icc a (a + 1), |deriv (deriv g) t| ≤ B)
    {t : ℝ} (ht : t ∈ Icc a (a + 1)) :
    |deriv g t| ≤ 2 / h * A + h / 2 * B := by
  by_cases hmid : t ≤ a + 1 / 2
  · obtain ⟨ξ, hξ, hEq⟩ := taylor_right hg hg' t hh0
    have hth : t + h ∈ Icc a (a + 1) := ⟨by linarith [ht.1], by linarith⟩
    have hξm : ξ ∈ Icc a (a + 1) := ⟨by linarith [ht.1, hξ.1], by linarith [hξ.2]⟩
    have h1 : h * |deriv g t| = |h * deriv g t| := by
      rw [abs_mul, abs_of_pos hh0]
    have h2 : h * deriv g t = g (t + h) - g t - h ^ 2 / 2 * deriv (deriv g) ξ := by linarith
    have h3 : |h * deriv g t| ≤ |g (t + h)| + |g t| + h ^ 2 / 2 * |deriv (deriv g) ξ| := by
      rw [h2]
      have htri1 := abs_sub (g (t + h) - g t) (h ^ 2 / 2 * deriv (deriv g) ξ)
      have htri2 := abs_sub (g (t + h)) (g t)
      have hpos : 0 ≤ h ^ 2 / 2 := by positivity
      rw [abs_mul, abs_of_nonneg hpos] at htri1
      linarith
    have h4 : h * |deriv g t| ≤ 2 * A + h ^ 2 / 2 * B := by
      have hA1 := hA (t + h) hth
      have hA2 := hA t ht
      have hB1 := hB ξ hξm
      nlinarith
    have h5 : |deriv g t| ≤ (2 * A + h ^ 2 / 2 * B) / h := (le_div_iff₀ hh0).mpr (by linarith)
    have h6 : (2 * A + h ^ 2 / 2 * B) / h = 2 / h * A + h / 2 * B := by field_simp
    linarith
  · obtain ⟨η, hη, hEq⟩ := taylor_left hg hg' t hh0
    have hth : t - h ∈ Icc a (a + 1) := ⟨by linarith, by linarith [ht.2]⟩
    have hηm : η ∈ Icc a (a + 1) := ⟨by linarith [hη.1], by linarith [ht.2, hη.2]⟩
    have h1 : h * |deriv g t| = |h * deriv g t| := by
      rw [abs_mul, abs_of_pos hh0]
    have h2 : h * deriv g t = h ^ 2 / 2 * deriv (deriv g) η - (g (t - h) - g t) := by linarith
    have h3 : |h * deriv g t| ≤ h ^ 2 / 2 * |deriv (deriv g) η| + |g (t - h)| + |g t| := by
      rw [h2]
      have htri1 := abs_sub (h ^ 2 / 2 * deriv (deriv g) η) (g (t - h) - g t)
      have htri2 := abs_sub (g (t - h)) (g t)
      have hpos : 0 ≤ h ^ 2 / 2 := by positivity
      rw [abs_mul, abs_of_nonneg hpos] at htri1
      linarith
    have h4 : h * |deriv g t| ≤ 2 * A + h ^ 2 / 2 * B := by
      have hA1 := hA (t - h) hth
      have hA2 := hA t ht
      have hB1 := hB η hηm
      nlinarith
    have h5 : |deriv g t| ≤ (2 * A + h ^ 2 / 2 * B) / h := (le_div_iff₀ hh0).mpr (by linarith)
    have h6 : (2 * A + h ^ 2 / 2 * B) / h = 2 / h * A + h / 2 * B := by field_simp
    linarith

/-- Global two-sided bound: `|g' x| ≤ A / h + B / 2 * h` for all `h > 0`. -/
private lemma global_deriv_bound {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    {A B h : ℝ} (hh0 : 0 < h)
    (hA : ∀ t : ℝ, |g t| ≤ A)
    (hB : ∀ t : ℝ, |deriv (deriv g) t| ≤ B)
    (x : ℝ) :
    |deriv g x| ≤ A / h + B / 2 * h := by
  obtain ⟨ξ, _, hEqR⟩ := taylor_right hg hg' x hh0
  obtain ⟨η, _, hEqL⟩ := taylor_left hg hg' x hh0
  have hsub : 2 * h * deriv g x =
      (g (x + h) - g (x - h)) - h ^ 2 / 2 * (deriv (deriv g) ξ - deriv (deriv g) η) := by
    linarith
  have habs : 2 * h * |deriv g x| = |2 * h * deriv g x| := by
    symm
    rw [abs_mul, abs_of_pos (by linarith)]
  have htri : |2 * h * deriv g x| ≤
      |g (x + h)| + |g (x - h)| + h ^ 2 / 2 * (|deriv (deriv g) ξ| + |deriv (deriv g) η|) := by
    rw [hsub]
    have h1 := abs_sub (g (x + h) - g (x - h)) (h ^ 2 / 2 * (deriv (deriv g) ξ - deriv (deriv g) η))
    have h2 := abs_sub (g (x + h)) (g (x - h))
    have h3 := abs_sub (deriv (deriv g) ξ) (deriv (deriv g) η)
    have hpos : 0 ≤ h ^ 2 / 2 := by positivity
    rw [abs_mul, abs_of_nonneg hpos] at h1
    nlinarith
  have hle : 2 * h * |deriv g x| ≤ 2 * A + h ^ 2 * B := by
    have hA1 := hA (x + h)
    have hA2 := hA (x - h)
    have hB1 := hB ξ
    have hB2 := hB η
    nlinarith
  have hdiv : |deriv g x| ≤ (2 * A + h ^ 2 * B) / (2 * h) :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * h)).mpr (by linarith)
  have hrew : (2 * A + h ^ 2 * B) / (2 * h) = A / h + B / 2 * h := by field_simp
  linarith

/-! ### 2. Global boundedness of all intermediate derivatives `1 ≤ k ≤ p` -/

private noncomputable def localSup (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  sSup ((fun t => |iteratedDeriv k f t|) '' Icc a (a + 1))

private lemma bddAbove_local (f : ℝ → ℝ) (p : ℕ)
    (hdiff : ∀ j, j < p → Differentiable ℝ (iteratedDeriv j f))
    (hb_p : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    (a : ℝ) (k : ℕ) (hk : k ≤ p) :
    BddAbove ((fun t => |iteratedDeriv k f t|) '' Icc a (a + 1)) := by
  by_cases hlt : k < p
  · exact (isCompact_Icc.image (hdiff k hlt).continuous.abs).bddAbove
  · have hkp : k = p := by omega
    subst hkp
    rcases hb_p with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro y ⟨t, _, rfl⟩
    exact hC ⟨t, rfl⟩

private lemma abs_le_localSup (f : ℝ → ℝ) (p : ℕ)
    (hdiff : ∀ j, j < p → Differentiable ℝ (iteratedDeriv j f))
    (hb_p : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    (a : ℝ) (k : ℕ) (hk : k ≤ p) {t : ℝ} (ht : t ∈ Icc a (a + 1)) :
    |iteratedDeriv k f t| ≤ localSup f a k :=
  le_csSup (bddAbove_local f p hdiff hb_p a k hk) ⟨t, ht, rfl⟩

private lemma localSup_nonneg (f : ℝ → ℝ) (p : ℕ)
    (hdiff : ∀ j, j < p → Differentiable ℝ (iteratedDeriv j f))
    (hb_p : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    (a : ℝ) (k : ℕ) (hk : k ≤ p) :
    0 ≤ localSup f a k :=
  le_trans (abs_nonneg _) (abs_le_localSup f p hdiff hb_p a k hk ⟨le_rfl, by linarith⟩)

private lemma localSup_step (f : ℝ → ℝ) (p : ℕ)
    (hdiff : ∀ j, j < p → Differentiable ℝ (iteratedDeriv j f))
    (hb_p : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    (a : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    localSup f a k ≤ 2 / h * localSup f a (k - 1) + h / 2 * localSup f a (k + 1) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hne : ((fun t => |iteratedDeriv k f t|) '' Icc a (a + 1)).Nonempty :=
    ⟨|iteratedDeriv k f a|, a, ⟨le_rfl, by linarith⟩, rfl⟩
  apply csSup_le hne
  rintro y ⟨t, ht, rfl⟩
  have hg : Differentiable ℝ (iteratedDeriv (k - 1) f) := hdiff (k - 1) (by omega)
  have hdk : iteratedDeriv k f = deriv (iteratedDeriv (k - 1) f) := by
    conv_lhs => rw [hk_eq]
    rw [iteratedDeriv_succ]
  have hdk1 : iteratedDeriv (k + 1) f = deriv (deriv (iteratedDeriv (k - 1) f)) := by
    rw [iteratedDeriv_succ, hdk]
  have hg' : Differentiable ℝ (deriv (iteratedDeriv (k - 1) f)) := by
    rw [← hdk]
    exact hdiff k hkp
  rw [hdk]
  apply local_deriv_bound hg hg' hh0 hh1
  · intro s hs
    exact abs_le_localSup f p hdiff hb_p a (k - 1) (by omega) hs
  · intro s hs
    rw [← hdk1]
    exact abs_le_localSup f p hdiff hb_p a (k + 1) (by omega) hs
  · exact ht

private noncomputable def weightRatio (p j : ℕ) : ℝ :=
  (16 : ℝ) ^ (-(p - j : ℤ) - 1)

private noncomputable def weight (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => weight p k * weightRatio p (k + 1)

private lemma weight_succ (p k : ℕ) :
    weight p (k + 1) = weight p k * (16 : ℝ) ^ (-(p - (k + 1) : ℤ) - 1) := rfl

private lemma weight_pos (p k : ℕ) : 0 < weight p k := by
  induction k with
  | zero => norm_num [weight]
  | succ k ih =>
    unfold weight weightRatio
    positivity

private lemma bddAbove_intermediate (f : ℝ → ℝ) (p : ℕ)
    (hdiff : ∀ j, j < p → Differentiable ℝ (iteratedDeriv j f))
    (hb_0 : BddAbove (Set.range fun x : ℝ => |f x|))
    (hb_p : BddAbove (Set.range fun x : ℝ => |iteratedDeriv p f x|))
    (k : ℕ) (hk : k ≤ p) :
    BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|) := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa [iteratedDeriv_zero] using hb_0
  by_cases hkp : k = p
  · subst hkp
    exact hb_p
  refine ⟨(M f 0 + weight p p * M f p) / (2 * weight p k), ?_⟩
  rintro y ⟨a, rfl⟩
  have hstep : ∀ j ∈ Finset.Ico 1 p,
      weight p j * localSup f a j ≤
        (1 / 4 : ℝ) * (weight p (j - 1) * localSup f a (j - 1)) +
        (1 / 4 : ℝ) * (weight p (j + 1) * localSup f a (j + 1)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    let h : ℝ := (1 / 2 : ℝ) * (16 : ℝ) ^ (-(p - j : ℤ))
    have hh0 : 0 < h := by positivity
    have hpow_le : (16 : ℝ) ^ (-(p - j : ℤ)) ≤ 1 := by
      have hexp : -(p - j : ℤ) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) hexp
    have hh1 : h ≤ 1 / 2 := by
      dsimp only [h]
      nlinarith
    have hloc := localSup_step f p hdiff hb_p a hj.1 hj.2 hh0 hh1
    have hw_pos : 0 < weight p j := weight_pos p j
    have hmul : weight p j * localSup f a j ≤
        weight p j * (2 / h) * localSup f a (j - 1) +
        weight p j * (h / 2) * localSup f a (j + 1) := by
      nlinarith
    have hj_eq : j = (j - 1) + 1 := by omega
    have hL : weight p j * (2 / h) = (1 / 4 : ℝ) * weight p (j - 1) := by
      conv_lhs => rw [hj_eq, weight_succ]
      have hexp : -((p : ℤ) - ((j - 1 : ℕ) + 1)) - 1 = -((p : ℤ) - (j : ℤ)) - 1 := by
        omega
      rw [hexp, zpow_sub₀ (by norm_num : (16 : ℝ) ≠ 0), zpow_one]
      have hne : (16 : ℝ) ^ (-((p : ℤ) - (j : ℤ))) ≠ 0 := by positivity
      dsimp only [h]
      field_simp
      ring
    have hR : weight p j * (h / 2) = (1 / 4 : ℝ) * weight p (j + 1) := by
      rw [weight_succ]
      have hexp : -((p : ℤ) - ((j : ℤ) + 1)) - 1 = -((p : ℤ) - (j : ℤ)) := by omega
      rw [hexp]
      dsimp only [h]
      ring
    rw [hL, hR] at hmul
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hleft_sum : ∑ j ∈ Finset.Ico 1 p, weight p (j - 1) * localSup f a (j - 1) ≤
      weight p 0 * localSup f a 0 + ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j := by
    have hshift : ∑ j ∈ Finset.Ico 1 p, weight p (j - 1) * localSup f a (j - 1) =
        ∑ j ∈ Finset.range (p - 1), weight p j * localSup f a j := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    rw [hshift]
    have hsub : Finset.range (p - 1) ⊆ insert 0 (Finset.Ico 1 p) := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    calc ∑ j ∈ Finset.range (p - 1), weight p j * localSup f a j
        ≤ ∑ j ∈ insert 0 (Finset.Ico 1 p), weight p j * localSup f a j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j hj _
          have hjp : j ≤ p := by
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · omega
            · rw [Finset.mem_Ico] at hj'; omega
          exact mul_nonneg (le_of_lt (weight_pos p j)) (localSup_nonneg f p hdiff hb_p a j hjp)
      _ = weight p 0 * localSup f a 0 + ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j := by
          rw [Finset.sum_insert (by simp)]
  have hright_sum : ∑ j ∈ Finset.Ico 1 p, weight p (j + 1) * localSup f a (j + 1) ≤
      weight p p * localSup f a p + ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j := by
    have hshift : ∑ j ∈ Finset.Ico 1 p, weight p (j + 1) * localSup f a (j + 1) =
        ∑ j ∈ Finset.Ico 2 (p + 1), weight p j * localSup f a j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; rfl
    rw [hshift]
    have hsub : Finset.Ico 2 (p + 1) ⊆ insert p (Finset.Ico 1 p) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      by_cases hjp : j = p
      · rw [hjp]; exact Finset.mem_insert_self p _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    calc ∑ j ∈ Finset.Ico 2 (p + 1), weight p j * localSup f a j
        ≤ ∑ j ∈ insert p (Finset.Ico 1 p), weight p j * localSup f a j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j hj _
          have hjp : j ≤ p := by
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · omega
            · rw [Finset.mem_Ico] at hj'; omega
          exact mul_nonneg (le_of_lt (weight_pos p j)) (localSup_nonneg f p hdiff hb_p a j hjp)
      _ = weight p p * localSup f a p + ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j := by
          rw [Finset.sum_insert (by simp)]
  have htot : ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j ≤
      (1 / 2 : ℝ) * (weight p 0 * localSup f a 0 + weight p p * localSup f a p) := by
    linarith
  have hk_mem : k ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsingle : weight p k * localSup f a k ≤
      ∑ j ∈ Finset.Ico 1 p, weight p j * localSup f a j := by
    apply Finset.single_le_sum (f := fun j => weight p j * localSup f a j)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact mul_nonneg (le_of_lt (weight_pos p j)) (localSup_nonneg f p hdiff hb_p a j (by omega))
    · exact hk_mem
  have hloc0 : localSup f a 0 ≤ M f 0 := by
    have hne : ((fun t => |iteratedDeriv 0 f t|) '' Icc a (a + 1)).Nonempty :=
      ⟨|iteratedDeriv 0 f a|, a, ⟨le_rfl, by linarith⟩, rfl⟩
    apply csSup_le hne
    rintro z ⟨t, _, rfl⟩
    exact abs_iteratedDeriv_le_M f 0 (by simpa [iteratedDeriv_zero] using hb_0) t
  have hlocp : localSup f a p ≤ M f p := by
    have hne : ((fun t => |iteratedDeriv p f t|) '' Icc a (a + 1)).Nonempty :=
      ⟨|iteratedDeriv p f a|, a, ⟨le_rfl, by linarith⟩, rfl⟩
    apply csSup_le hne
    rintro z ⟨t, _, rfl⟩
    exact abs_iteratedDeriv_le_M f p hb_p t
  have hwk_pos : 0 < weight p k := weight_pos p k
  have hwp_pos : 0 < weight p p := weight_pos p p
  have hbound : weight p k * |iteratedDeriv k f a| ≤
      (M f 0 + weight p p * M f p) / 2 := by
    have hka : |iteratedDeriv k f a| ≤ localSup f a k :=
      abs_le_localSup f p hdiff hb_p a k hk ⟨le_rfl, by linarith⟩
    have hw0 : weight p 0 = 1 := rfl
    rw [hw0, one_mul] at htot
    nlinarith
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * weight p k)]
  linarith

/-! ### 3. Hadamard–Landau step `M_k^2 ≤ 2 M_{k-1} M_{k+1}` and discrete convexity -/

private lemma M_sq_le_two_mul (f : ℝ → ℝ) {k : ℕ}
    (hg : Differentiable ℝ (iteratedDeriv k f))
    (hg' : Differentiable ℝ (iteratedDeriv (k + 1) f))
    (hb0 : BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|))
    (hb2 : BddAbove (Set.range fun x : ℝ => |iteratedDeriv (k + 2) f x|)) :
    M f (k + 1) ^ 2 ≤ 2 * M f k * M f (k + 2) := by
  have hA0 : 0 ≤ M f k := M_nonneg f k
  have hB0 : 0 ≤ M f (k + 2) := M_nonneg f (k + 2)
  have hM1_0 : 0 ≤ M f (k + 1) := M_nonneg f (k + 1)
  have hstep : ∀ h : ℝ, 0 < h → M f (k + 1) ≤ M f k / h + M f (k + 2) / 2 * h := by
    intro h hh
    apply M_le_of_forall f (k + 1)
    intro x
    rw [iteratedDeriv_succ]
    have hg'_eq : Differentiable ℝ (deriv (iteratedDeriv k f)) := by
      simpa [iteratedDeriv_succ] using hg'
    apply global_deriv_bound hg hg'_eq hh
    · exact abs_iteratedDeriv_le_M f k hb0
    · intro t
      have : deriv (deriv (iteratedDeriv k f)) t = iteratedDeriv (k + 2) f t := by
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
      rw [this]
      exact abs_iteratedDeriv_le_M f (k + 2) hb2 t
  by_cases hA : M f k = 0
  · have hM1 : M f (k + 1) = 0 := by
      apply le_antisymm _ hM1_0
      by_contra hpos
      push Not at hpos
      have hBpos : 0 < M f (k + 2) := by
        by_contra hB0'
        have hBeq : M f (k + 2) = 0 := le_antisymm (not_lt.mp hB0') hB0
        have := hstep 1 one_pos
        rw [hA, hBeq] at this
        linarith
      have := hstep (M f (k + 1) / M f (k + 2)) (div_pos hpos hBpos)
      rw [hA, zero_div, zero_add] at this
      have hcalc : M f (k + 2) / 2 * (M f (k + 1) / M f (k + 2)) = M f (k + 1) / 2 := by
        field_simp
      linarith
    rw [hM1, hA]; norm_num
  · by_cases hB : M f (k + 2) = 0
    · have hM1 : M f (k + 1) = 0 := by
        apply le_antisymm _ hM1_0
        by_contra hpos
        push Not at hpos
        have hApos : 0 < M f k := lt_of_le_of_ne hA0 (Ne.symm hA)
        have := hstep (2 * M f k / M f (k + 1)) (div_pos (by linarith) hpos)
        rw [hB, zero_div, zero_mul, add_zero] at this
        have hcalc : M f k / (2 * M f k / M f (k + 1)) = M f (k + 1) / 2 := by
          field_simp
        linarith
      rw [hM1, hB]; norm_num
    · have hApos : 0 < M f k := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBpos : 0 < M f (k + 2) := lt_of_le_of_ne hB0 (Ne.symm hB)
      let h : ℝ := Real.sqrt (2 * M f k / M f (k + 2))
      have hh : 0 < h := Real.sqrt_pos.mpr (div_pos (by linarith) hBpos)
      have hle := hstep h hh
      have hsq : h ^ 2 = 2 * M f k / M f (k + 2) :=
        Real.sq_sqrt (le_of_lt (div_pos (by linarith) hBpos))
      have hprod : (M f k / h + M f (k + 2) / 2 * h) ^ 2 = 2 * M f k * M f (k + 2) := by
        have hh_ne : h ≠ 0 := ne_of_gt hh
        have hB_ne : M f (k + 2) ≠ 0 := ne_of_gt hBpos
        calc (M f k / h + M f (k + 2) / 2 * h) ^ 2
            = (M f k) ^ 2 / h ^ 2 + M f k * M f (k + 2) + (M f (k + 2)) ^ 2 / 4 * h ^ 2 := by
              field_simp; ring
          _ = (M f k) ^ 2 / (2 * M f k / M f (k + 2)) + M f k * M f (k + 2) +
                (M f (k + 2)) ^ 2 / 4 * (2 * M f k / M f (k + 2)) := by rw [hsq]
          _ = 2 * M f k * M f (k + 2) := by field_simp; ring
      nlinarith

/-- Discrete convexity: if `2 * a j ≤ a (j - 1) + a (j + 1)` for all `1 ≤ j < p`,
then `p * a k ≤ (p - k) * a 0 + k * a p` for all `k ≤ p`. -/
private lemma discrete_convex {p : ℕ} (a : ℕ → ℝ)
    (hconv : ∀ j : ℕ, 1 ≤ j → j < p → 2 * a j ≤ a (j - 1) + a (j + 1)) :
    ∀ k : ℕ, k ≤ p → (p : ℝ) * a k ≤ ((p : ℝ) - (k : ℝ)) * a 0 + (k : ℝ) * a p := by
  have hmono : ∀ i j : ℕ, i ≤ j → j < p → a (i + 1) - a i ≤ a (j + 1) - a j := by
    intro i j hij hjp
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ j ih =>
      by_cases h : i ≤ j
      · have h1 := ih h (by omega)
        have h2 := hconv (j + 1) (by omega) hjp
        simp only [Nat.add_sub_cancel] at h2
        linarith
      · have : i = j + 1 := by omega
        subst this; exact le_rfl
  intro k hkp
  have hleft : (k : ℝ) * (a k - a 0) ≤
      (k : ℝ) * ∑ j ∈ Finset.range k, (a (j + 1) - a j) := by
    have ht : ∑ j ∈ Finset.range k, (a (j + 1) - a j) = a k - a 0 :=
      Finset.sum_range_sub a k
    rw [ht]
  have hright : ∑ j ∈ Finset.Ico k p, (a (j + 1) - a j) = a p - a k := by
    have h1 := Finset.sum_range_sub a p
    have h2 := Finset.sum_range_sub a k
    have hsplit : ∑ j ∈ Finset.range p, (a (j + 1) - a j) =
        ∑ j ∈ Finset.range k, (a (j + 1) - a j) + ∑ j ∈ Finset.Ico k p, (a (j + 1) - a j) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (by intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega))]
      congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    linarith
  have hcross : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico k p, (a (i + 1) - a i) ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico k p, (a (j + 1) - a j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    exact hmono i j (by omega) hj.2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hcross
  simp_rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hcross
  rw [← Finset.mul_sum, Finset.sum_range_sub a k, hright] at hcross
  have hcast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hkp
  rw [hcast] at hcross
  linarith

private lemma M_zero_propagates_right (f : ℝ → ℝ) {k : ℕ} (h : M f k = 0)
    (hb : BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|)) :
    M f (k + 1) = 0 := by
  have hzero : iteratedDeriv k f = 0 := by
    funext x
    have hle := abs_iteratedDeriv_le_M f k hb x
    rw [h] at hle
    exact abs_nonpos_iff.mp hle
  have hzero' : iteratedDeriv (k + 1) f = 0 := by
    rw [iteratedDeriv_succ, hzero]
    exact deriv_const' (0 : ℝ)
  unfold M
  simp [hzero']

private lemma div_algebra_aux {p k L2 L0 Lp : ℝ} (hp : p ≠ 0) :
    ((p * k * (p - k) / 2) * L2 + (p - k) * L0 + k * Lp) / p =
      (k * (p - k) / 2) * L2 + (1 - k / p) * L0 + (k / p) * Lp := by
  field_simp

private theorem solution_aux : type_of% @OMA.S_mo_388694.main := by
  intro p f hdiff hb0 hbp k hk1 hkp
  have hball : ∀ j : ℕ, j ≤ p → BddAbove (Set.range fun x : ℝ => |iteratedDeriv j f x|) :=
    fun j hj => bddAbove_intermediate f p hdiff hb0 hbp j hj
  refine ⟨hball k hkp, ?_⟩
  have hM0_nn : 0 ≤ M f 0 := M_nonneg f 0
  have hMp_nn : 0 ≤ M f p := M_nonneg f p
  have hMk_nn : 0 ≤ M f k := M_nonneg f k
  have hsq : ∀ j : ℕ, 1 ≤ j → j < p → M f j ^ 2 ≤ 2 * M f (j - 1) * M f (j + 1) := by
    intro j hj1 hjp
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact M_sq_le_two_mul f (hdiff m (by omega)) (hdiff (m + 1) hjp)
      (hball m (by omega)) (hball (m + 2) (by omega))
  by_cases hMk0 : M f k = 0
  · rw [hMk0]
    positivity
  have hMk_pos : 0 < M f k := lt_of_le_of_ne hMk_nn (Ne.symm hMk0)
  have hM_pos : ∀ j : ℕ, j ≤ p → 0 < M f j := by
    intro j hjp
    by_contra hle
    have hMj0 : M f j = 0 := le_antisymm (not_lt.mp hle) (M_nonneg f j)
    have hprop : ∀ m : ℕ, j ≤ m → m ≤ p → M f m = 0 := by
      intro m hjm hmp
      induction m with
      | zero =>
        have : j = 0 := by omega
        subst this; exact hMj0
      | succ m ih =>
        by_cases h : j ≤ m
        · exact M_zero_propagates_right f (ih h (by omega)) (hball m (by omega))
        · have : j = m + 1 := by omega
          subst this; exact hMj0
    by_cases hjk : j ≤ k
    · exact hMk0 (hprop k hjk hkp)
    · have hMp0 : M f p = 0 := hprop p hjp le_rfl
      have hdown : ∀ m : ℕ, 1 ≤ m → m ≤ p → M f m = 0 := by
        intro m hm1 hmp
        obtain ⟨d, hd⟩ : ∃ d, m = p - d := ⟨p - m, by omega⟩
        induction d generalizing m with
        | zero =>
          have : m = p := by omega
          subst this; exact hMp0
        | succ d ih =>
          by_cases hmp' : m = p
          · subst hmp'; exact hMp0
          · have hnext : M f (m + 1) = 0 := ih (m + 1) (by omega) (by omega) (by omega)
            have hsq' := hsq m hm1 (by omega)
            rw [hnext, mul_zero] at hsq'
            nlinarith [M_nonneg f m]
      exact hMk0 (hdown k hk1 hkp)
  let a : ℕ → ℝ := fun j => Real.log (M f j) + ((j : ℝ) ^ 2 / 2) * Real.log 2
  have hconv : ∀ j : ℕ, 1 ≤ j → j < p → 2 * a j ≤ a (j - 1) + a (j + 1) := by
    intro j hj1 hjp
    have hsq' := hsq j hj1 hjp
    have hpos_j := hM_pos j (by omega)
    have hpos_jm := hM_pos (j - 1) (by omega)
    have hpos_jp := hM_pos (j + 1) (by omega)
    have hlog := Real.log_le_log (by positivity) hsq'
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hpos_jp),
      Real.log_mul (by norm_num) (ne_of_gt hpos_jm)] at hlog
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hj1
    dsimp only [a]
    rw [hcast]
    push_cast at hlog ⊢
    linarith
  have hdc := discrete_convex a hconv k hkp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog_ineq : Real.log (M f k) ≤
      ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) * Real.log 2 +
      (1 - (k : ℝ) / (p : ℝ)) * Real.log (M f 0) +
      ((k : ℝ) / (p : ℝ)) * Real.log (M f p) := by
    dsimp only [a] at hdc
    have h1 : (p : ℝ) * Real.log (M f k) ≤
        ((p : ℝ) * (k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) * Real.log 2 +
        ((p : ℝ) - (k : ℝ)) * Real.log (M f 0) +
        (k : ℝ) * Real.log (M f p) := by
      linarith
    have hdiv := (le_div_iff₀' hp_pos).mpr h1
    have hrew := div_algebra_aux (p := (p : ℝ)) (k := (k : ℝ))
      (L2 := Real.log 2) (L0 := Real.log (M f 0)) (Lp := Real.log (M f p)) (ne_of_gt hp_pos)
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log hMk_pos, Real.exp_add, Real.exp_add] at hexp
  have he1 : Real.exp (((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) * Real.log 2) =
      (2 : ℝ) ^ ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have he2 : Real.exp ((1 - (k : ℝ) / (p : ℝ)) * Real.log (M f 0)) =
      M f 0 ^ (1 - (k : ℝ) / (p : ℝ)) := by
    rw [Real.rpow_def_of_pos (hM_pos 0 (Nat.zero_le p)), mul_comm]
  have he3 : Real.exp (((k : ℝ) / (p : ℝ)) * Real.log (M f p)) =
      M f p ^ ((k : ℝ) / (p : ℝ)) := by
    rw [Real.rpow_def_of_pos (hM_pos p le_rfl), mul_comm]
  rw [he1, he2, he3] at hexp
  exact hexp

end OMA.S_mo_388694_Proof

theorem OMA.solution : type_of% @OMA.S_mo_388694.main :=
  OMA.S_mo_388694_Proof.solution_aux
