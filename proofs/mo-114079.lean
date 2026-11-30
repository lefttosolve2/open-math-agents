import OMAStatements.S_mo_114079

namespace OMA.P_mo_114079

open OMA.S_mo_114079

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private def toC (p : P2) : ℂ := ⟨p 0, p 1⟩

private lemma toC_sub (u w : P2) : toC (u - w) = toC u - toC w := by
  apply Complex.ext <;> simp [toC]

private lemma toC_inj : Function.Injective toC := by
  intro u w h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma norm_toC (u : P2) : ‖toC u‖ = ‖u‖ := by
  have h1 : ‖toC u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [toC, sq]
  have h2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq]
  have hnn1 : 0 ≤ ‖toC u‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

private lemma inner_eq_re_mul_conj (u w : P2) :
    inner ℝ u w = (toC u * starRingEnd ℂ (toC w)).re := by
  rw [PiLp.inner_apply]
  simp [toC, Fin.sum_univ_two]
  ring

private lemma angle_im_eq_zero {u w : P2} (hu : u ≠ 0) (hw : w ≠ 0) {θ : ℝ}
    (hθ : InnerProductGeometry.angle u w = θ) :
    ∃ s : Bool,
      (Complex.exp (((if s then -θ else θ) : ℂ) * Complex.I) * (toC u / toC w)).im = 0 := by
  have huC : toC u ≠ 0 := fun h => hu (toC_inj (h.trans (by apply Complex.ext <;> simp [toC])))
  have hwC : toC w ≠ 0 := fun h => hw (toC_inj (h.trans (by apply Complex.ext <;> simp [toC])))
  have hnu : 0 < ‖toC u‖ := norm_pos_iff.mpr huC
  have hnw : 0 < ‖toC w‖ := norm_pos_iff.mpr hwC
  set z := toC u / toC w
  have hz_norm : ‖z‖ = ‖toC u‖ / ‖toC w‖ := norm_div _ _
  have hcos : Real.cos θ = z.re / ‖z‖ := by
    rw [← hθ, InnerProductGeometry.cos_angle, inner_eq_re_mul_conj, ← norm_toC u, ← norm_toC w]
    have hdiv : z = (toC u * starRingEnd ℂ (toC w)) / ((‖toC w‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]
      rw [div_eq_mul_inv, ← Complex.normSq_eq_norm_sq, Complex.inv_def]
      push_cast; ring
    have hzre : z.re = (toC u * starRingEnd ℂ (toC w)).re / ‖toC w‖ ^ 2 := by
      rw [hdiv, Complex.div_ofReal_re]
    rw [hzre, hz_norm]
    field_simp [hnu.ne', hnw.ne']
  have hsin_sq : Real.sin θ ^ 2 = (z.im / ‖z‖) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hzpos : ‖z‖ ≠ 0 := by rw [hz_norm]; positivity
    rw [hcos] at h1
    field_simp [hzpos] at h1 ⊢
    nlinarith
  have hsin_cases : z.im / ‖z‖ = Real.sin θ ∨ z.im / ‖z‖ = -Real.sin θ := by
    have : (z.im / ‖z‖ - Real.sin θ) * (z.im / ‖z‖ + Real.sin θ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hcheck : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → z.im / ‖z‖ = sgn * Real.sin θ →
      (Complex.exp (((-(sgn * θ) : ℝ) : ℂ) * Complex.I) * z).im = 0 := by
    intro sgn hsgn12 hsgn
    have hzre : z.re = ‖z‖ * Real.cos θ := by
      have hzpos : ‖z‖ ≠ 0 := by rw [hz_norm]; positivity
      rw [hcos]; field_simp [hzpos]
    have hzim : z.im = ‖z‖ * (sgn * Real.sin θ) := by
      have hzpos : ‖z‖ ≠ 0 := by rw [hz_norm]; positivity
      rw [← hsgn]; field_simp [hzpos]
    rw [Complex.exp_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    have hcre : (Complex.cos (-(sgn * θ) : ℝ)).re = Real.cos (-(sgn * θ)) := by
      simpa using Complex.cos_ofReal_re (-(sgn * θ))
    have hcim : (Complex.cos (-(sgn * θ) : ℝ)).im = 0 := by
      simpa using Complex.cos_ofReal_im (-(sgn * θ))
    have hsre : (Complex.sin (-(sgn * θ) : ℝ)).re = Real.sin (-(sgn * θ)) := by
      simpa using Complex.sin_ofReal_re (-(sgn * θ))
    have hsim : (Complex.sin (-(sgn * θ) : ℝ)).im = 0 := by
      simpa using Complex.sin_ofReal_im (-(sgn * θ))
    rw [hcre, hcim, hsre, hsim, hzre, hzim]
    rcases hsgn12 with rfl | rfl
    · simp [Real.cos_neg, Real.sin_neg]; ring
    · simp; ring
  rcases hsin_cases with hpos | hneg
  · refine ⟨true, ?_⟩
    have h := hcheck 1 (Or.inl rfl) (by simpa using hpos)
    simpa using h
  · refine ⟨false, ?_⟩
    have h := hcheck (-1) (Or.inr rfl) (by simpa using hneg)
    simpa using h

-- Mod-5 induction: ((-1 - 3*I)^k).im ≠ 0 for all k ≥ 1
private lemma pow_neg1_sub_3I_im_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    (((-1 : ℂ) - 3 * Complex.I) ^ k).im ≠ 0 := by
  have hmod : ∀ n : ℕ, ∃ a b : ℤ,
      (((-1 : ℂ) - 3 * Complex.I) ^ (n + 1)) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 5 = (2 * b) % 5 ∧ b % 5 ≠ 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨-1, -3, by simp; ring, by decide, by decide⟩
    | succ m ih =>
      obtain ⟨a, b, hab, hrel, hb0⟩ := ih
      refine ⟨-a + 3 * b, -3 * a - b, ?_, ?_, ?_⟩
      · rw [pow_succ, hab]; push_cast
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -3 * (b : ℂ) * hI2
      · omega
      · omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, b, hab, _, hb0⟩ := hmod m
  rw [hab]
  have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = (b : ℝ) := by simp
  rw [him]
  have hbne : b ≠ 0 := by omega
  exact Int.cast_ne_zero.mpr hbne

private def v0 : P2 := !₂[1, 0]
private def v1 : P2 := !₂[0, 1]
private def v2 : P2 := !₂[-2, 0]

private lemma S_countable :
    Set.Countable {p : P2 | p ≠ v0 ∧ p ≠ v1 ∧ p ≠ v2 ∧
      (∃ q0 : ℚ, InnerProductGeometry.angle (v0 - p) (v1 - p) = (q0 : ℝ) * Real.pi) ∧
      (∃ q1 : ℚ, InnerProductGeometry.angle (v1 - p) (v2 - p) = (q1 : ℝ) * Real.pi)} := by
  let cell : ℚ × ℚ × Bool × Bool → Set P2 := fun ⟨q0, q1, s0, s1⟩ =>
    {p : P2 | p ≠ v1 ∧
      let t := (toC p - toC v1)⁻¹
      let c0 := Complex.exp (((if s0 then -((q0 : ℝ) * Real.pi) else (q0 : ℝ) * Real.pi) : ℂ) * Complex.I)
      let c1 := Complex.exp (((if s1 then -((q1 : ℝ) * Real.pi) else (q1 : ℝ) * Real.pi) : ℂ) * Complex.I)
      (c0 * (1 + (toC v1 - toC v0) * t)).im = 0 ∧
      (c1 * (1 + (toC v1 - toC v2) * t)).im = 0}
  have hsub :
      {p : P2 | p ≠ v0 ∧ p ≠ v1 ∧ p ≠ v2 ∧
        (∃ q0 : ℚ, InnerProductGeometry.angle (v0 - p) (v1 - p) = (q0 : ℝ) * Real.pi) ∧
        (∃ q1 : ℚ, InnerProductGeometry.angle (v1 - p) (v2 - p) = (q1 : ℝ) * Real.pi)} ⊆
      ⋃ idx : ℚ × ℚ × Bool × Bool, cell idx := by
    intro p ⟨hp0, hp1, hp2, ⟨q0, hq0⟩, ⟨q1, hq1⟩⟩
    have h0 := angle_im_eq_zero (sub_ne_zero.mpr hp0.symm) (sub_ne_zero.mpr hp1.symm) hq0
    have h1 := angle_im_eq_zero (sub_ne_zero.mpr hp2.symm) (sub_ne_zero.mpr hp1.symm)
      (θ := (q1 : ℝ) * Real.pi) (by rw [InnerProductGeometry.angle_comm]; exact hq1)
    obtain ⟨s0, hs0⟩ := h0
    obtain ⟨s1, hs1⟩ := h1
    refine Set.mem_iUnion.mpr ⟨(q0, q1, s0, s1), hp1, ?_, ?_⟩
    · have hne : toC p - toC v1 ≠ 0 := by
        intro h; exact hp1 (toC_inj (sub_eq_zero.mp h))
      have hrat : toC (v0 - p) / toC (v1 - p) = 1 + (toC v1 - toC v0) * (toC p - toC v1)⁻¹ := by
        rw [toC_sub, toC_sub]
        have hne' : toC v1 - toC p ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      simpa [hrat] using hs0
    · have hne : toC p - toC v1 ≠ 0 := by
        intro h; exact hp1 (toC_inj (sub_eq_zero.mp h))
      have hrat : toC (v2 - p) / toC (v1 - p) = 1 + (toC v1 - toC v2) * (toC p - toC v1)⁻¹ := by
        rw [toC_sub, toC_sub]
        have hne' : toC v1 - toC p ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      simpa [hrat] using hs1
  apply Set.Countable.mono hsub
  apply Set.countable_iUnion
  rintro ⟨q0, q1, s0, s1⟩
  apply Set.Subsingleton.countable
  intro p₁ hp₁ p₂ hp₂
  rcases hp₁ with ⟨hp1_ne, h1a, h1b⟩
  rcases hp₂ with ⟨hp2_ne, h2a, h2b⟩
  set c0 := Complex.exp (((if s0 then -((q0 : ℝ) * Real.pi) else (q0 : ℝ) * Real.pi) : ℂ) * Complex.I)
  set c1 := Complex.exp (((if s1 then -((q1 : ℝ) * Real.pi) else (q1 : ℝ) * Real.pi) : ℂ) * Complex.I)
  set α := c0 * (toC v1 - toC v0)
  set β := c1 * (toC v1 - toC v2)
  set t₁ := (toC p₁ - toC v1)⁻¹
  set t₂ := (toC p₂ - toC v1)⁻¹
  set δ := t₁ - t₂
  by_cases hδ : δ = 0
  · have ht : t₁ = t₂ := sub_eq_zero.mp hδ
    have hz : toC p₁ - toC v1 = toC p₂ - toC v1 := inv_injective ht
    exact toC_inj (by linear_combination hz)
  · exfalso
    have hαδ : (α * δ).im = 0 := by
      have hdiff : α * δ = c0 * (1 + (toC v1 - toC v0) * t₁) - c0 * (1 + (toC v1 - toC v0) * t₂) := by
        dsimp [α, δ]; ring
      rw [hdiff, Complex.sub_im, h1a, h2a, sub_self]
    have hβδ : (β * δ).im = 0 := by
      have hdiff : β * δ = c1 * (1 + (toC v1 - toC v2) * t₁) - c1 * (1 + (toC v1 - toC v2) * t₂) := by
        dsimp [β, δ]; ring
      rw [hdiff, Complex.sub_im, h1b, h2b, sub_self]
    have hv10 : toC v1 - toC v0 = -1 + Complex.I := by
      apply Complex.ext <;> simp [toC, v0, v1]
    have hv12 : toC v1 - toC v2 = 2 + Complex.I := by
      apply Complex.ext <;> simp [toC, v1, v2]
    have hα_ne : α ≠ 0 := by
      dsimp [α]; rw [hv10]
      apply mul_ne_zero (Complex.exp_ne_zero _)
      intro h; have := congrArg Complex.re h; simp at this
    have hαδ_ne : α * δ ≠ 0 := mul_ne_zero hα_ne hδ
    have hreal : (β / α).im = 0 := by
      have hrat : β / α = (β * δ) / (α * δ) := by field_simp [hα_ne, hδ]
      rw [hrat]
      have h1 : α * δ = ((α * δ).re : ℂ) := Complex.ext rfl (by simpa using hαδ)
      have h2 : β * δ = ((β * δ).re : ℂ) := Complex.ext rfl (by simpa using hβδ)
      rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_im]
    let r : ℚ := (if s1 then -q1 else q1) - (if s0 then -q0 else q0)
    have hpow_real : ((β / α) ^ (2 * r.den)).im = 0 := by
      have hba : β / α = ((β / α).re : ℂ) := Complex.ext rfl (by simpa using hreal)
      rw [hba, ← Complex.ofReal_pow, Complex.ofReal_im]
    have hratio : β / α = Complex.exp (((r : ℝ) * Real.pi : ℂ) * Complex.I) * ((-1 - 3 * Complex.I) / 2) := by
      dsimp [α, β]
      rw [hv10, hv12]
      have hdiv_exp : c1 / c0 = Complex.exp (((r : ℝ) * Real.pi : ℂ) * Complex.I) := by
        dsimp [c0, c1, r]
        rw [← Complex.exp_sub]
        congr 1
        cases s0 <;> cases s1 <;> simp <;> push_cast <;> ring
      have hdiv_num : (2 + Complex.I) / (-1 + Complex.I) = (-1 - 3 * Complex.I) / 2 := by
        have hne : (-1 : ℂ) + Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this
        rw [div_eq_div_iff hne (by norm_num)]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination 3 * hI2
      calc c1 * (2 + Complex.I) / (c0 * (-1 + Complex.I))
          = (c1 / c0) * ((2 + Complex.I) / (-1 + Complex.I)) :=
            mul_div_mul_comm c1 (2 + Complex.I) c0 (-1 + Complex.I)
        _ = Complex.exp (((r : ℝ) * Real.pi : ℂ) * Complex.I) * ((-1 - 3 * Complex.I) / 2) := by
            rw [hdiv_exp, hdiv_num]
    rw [hratio, mul_pow] at hpow_real
    have hexp_one : (Complex.exp (((r : ℝ) * Real.pi : ℂ) * Complex.I)) ^ (2 * r.den) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hmul : (2 * r.den : ℕ) * (((r : ℝ) * Real.pi : ℂ) * Complex.I) =
          (r.num : ℂ) * (2 * Real.pi * Complex.I) := by
        have hr : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
        have hrC : (r : ℂ) * (r.den : ℂ) = (r.num : ℂ) := by exact_mod_cast hr
        push_cast
        linear_combination 2 * (Real.pi : ℂ) * Complex.I * hrC
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp_one, one_mul, div_pow] at hpow_real
    have him0 : ((-1 - 3 * Complex.I) ^ (2 * r.den)).im = 0 := by
      have h2ne : ((2 : ℝ) ^ (2 * r.den)) ≠ 0 := by positivity
      have hEq : ((-1 - 3 * Complex.I) ^ (2 * r.den) / (2 : ℂ) ^ (2 * r.den)).im =
          ((-1 - 3 * Complex.I) ^ (2 * r.den)).im / (2 : ℝ) ^ (2 * r.den) := by
        rw [show (2 : ℂ) ^ (2 * r.den) = (((2 : ℝ) ^ (2 * r.den) : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.div_ofReal_im _ _
      rw [hEq, div_eq_zero_iff] at hpow_real
      exact hpow_real.resolve_right h2ne
    exact pow_neg1_sub_3I_im_ne_zero (2 * r.den) (by have := r.pos; omega) him0

private lemma bad_param_countable (u : P2) (hu : u ≠ 0) (v : P2) (p : P2)
    (hpv : p ≠ v) (hnotline : ∀ t : ℝ, p ≠ t • u) :
    Set.Countable {t : ℝ | ∃ q : ℚ,
      InnerProductGeometry.angle (v - p) (t • u - p) = (q : ℝ) * Real.pi} := by
  let cell : ℚ × Bool → Set ℝ := fun ⟨q, s⟩ =>
    let c := Complex.exp (((if s then -((q : ℝ) * Real.pi) else (q : ℝ) * Real.pi) : ℂ) * Complex.I)
    {t : ℝ | (c * ((toC (t • u) - toC p) / (toC v - toC p))).im = 0}
  have hsub : {t : ℝ | ∃ q : ℚ,
      InnerProductGeometry.angle (v - p) (t • u - p) = (q : ℝ) * Real.pi} ⊆
      ⋃ qs : ℚ × Bool, cell qs := by
    intro t ⟨q, hq⟩
    have htu : t • u - p ≠ 0 := fun h => hnotline t (sub_eq_zero.mp h).symm
    have hvp : v - p ≠ 0 := sub_ne_zero.mpr hpv.symm
    have hq' : InnerProductGeometry.angle (t • u - p) (v - p) = (q : ℝ) * Real.pi := by
      rw [InnerProductGeometry.angle_comm]; exact hq
    obtain ⟨s, hs⟩ := angle_im_eq_zero htu hvp hq'
    refine Set.mem_iUnion.mpr ⟨(q, s), ?_⟩
    simpa [cell, toC_sub] using hs
  apply Set.Countable.mono hsub
  apply Set.countable_iUnion
  rintro ⟨q, s⟩
  apply Set.Subsingleton.countable
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  set c := Complex.exp (((if s then -((q : ℝ) * Real.pi) else (q : ℝ) * Real.pi) : ℂ) * Complex.I)
  set α := c / (toC v - toC p)
  have htu : ∀ t : ℝ, toC (t • u) = (t : ℂ) * toC u := by
    intro t; apply Complex.ext <;> simp [toC]
  have h1 : ((t₁ : ℂ) * (α * toC u) - α * toC p).im = 0 := by
    have : c * ((toC (t₁ • u) - toC p) / (toC v - toC p)) =
        (t₁ : ℂ) * (α * toC u) - α * toC p := by rw [htu]; dsimp [α]; ring
    rw [← this]; exact ht₁
  have h2 : ((t₂ : ℂ) * (α * toC u) - α * toC p).im = 0 := by
    have : c * ((toC (t₂ • u) - toC p) / (toC v - toC p)) =
        (t₂ : ℂ) * (α * toC u) - α * toC p := by rw [htu]; dsimp [α]; ring
    rw [← this]; exact ht₂
  have hdiff : (((t₁ - t₂ : ℝ) : ℂ) * (α * toC u)).im = 0 := by
    have : (((t₁ - t₂ : ℝ) : ℂ) * (α * toC u)) =
        ((t₁ : ℂ) * (α * toC u) - α * toC p) - ((t₂ : ℂ) * (α * toC u) - α * toC p) := by
      push_cast; ring
    rw [this, Complex.sub_im, h1, h2, sub_self]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hdiff
  have hαu_im : (α * toC u).im = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hαp_im : (α * toC p).im = 0 := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hαu_im] at h1
    linarith
  have hα_ne : α ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (fun h => hpv (toC_inj (sub_eq_zero.mp h).symm))
  have huC_ne : toC u ≠ 0 := fun h => hu (toC_inj (h.trans (by apply Complex.ext <;> simp [toC])))
  have hαu_ne : α * toC u ≠ 0 := mul_ne_zero hα_ne huC_ne
  have hαu_re : (α * toC u).re ≠ 0 := by
    intro hre; exact hαu_ne (Complex.ext hre hαu_im)
  let t0 : ℝ := (α * toC p).re / (α * toC u).re
  have heqC : α * toC p = (t0 : ℂ) * (α * toC u) := by
    apply Complex.ext
    · change (α * toC p).re = ((t0 : ℂ) * (α * toC u)).re
      rw [Complex.mul_re (t0 : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [t0]; field_simp [hαu_re]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hαu_im, mul_zero, zero_mul,
        add_zero, hαp_im]
  have hpC : toC p = toC (t0 • u) := by
    rw [htu]
    exact mul_left_cancel₀ hα_ne (by linear_combination heqC)
  exact hnotline t0 (toC_inj hpC)

private lemma exists_mem_Ioo_not_mem_countable {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hE : E.Countable) : ∃ x ∈ Set.Ioo a b, x ∉ E := by
  by_contra h
  push Not at h
  have hsub : Set.Ioo a b ⊆ E := h
  have hcnt : (Set.Ioo a b).Countable := hE.mono hsub
  have hunc : ¬ (Set.Ioo a b).Countable := by
    intro hc
    have hcard := Cardinal.mk_Ioo_real hab
    have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [hcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  exact hunc hcnt

end OMA.P_mo_114079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114079.main) := by
  intro hall
  let S : Set OMA.P_mo_114079.P2 :=
    {p | p ≠ OMA.P_mo_114079.v0 ∧ p ≠ OMA.P_mo_114079.v1 ∧ p ≠ OMA.P_mo_114079.v2 ∧
      (∃ q0 : ℚ, InnerProductGeometry.angle (OMA.P_mo_114079.v0 - p) (OMA.P_mo_114079.v1 - p) =
        (q0 : ℝ) * Real.pi) ∧
      (∃ q1 : ℚ, InnerProductGeometry.angle (OMA.P_mo_114079.v1 - p) (OMA.P_mo_114079.v2 - p) =
        (q1 : ℝ) * Real.pi)}
  have hS : S.Countable := OMA.P_mo_114079.S_countable
  let u3 : OMA.P_mo_114079.P2 := !₂[-1, -1]
  let u4 : OMA.P_mo_114079.P2 := !₂[1, -1]
  have hu3 : u3 ≠ 0 := by intro h; have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [u3] at this
  have hu4 : u4 ≠ 0 := by intro h; have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [u4] at this
  -- Step 1: avoid S_bad = {p ∈ S | p ≠ 0 ∧ p 0 + p 1 = 0} using b ∈ (3/4, 1)
  let Sbad : Set OMA.P_mo_114079.P2 := {p ∈ S | p ≠ 0 ∧ p 0 + p 1 = 0}
  have hSbad : Sbad.Countable := hS.mono (fun _ h => h.1)
  let E_b : Set ℝ := ⋃ p ∈ Sbad, {t : ℝ | ∃ q : ℚ,
    InnerProductGeometry.angle (OMA.P_mo_114079.v2 - p) (t • u3 - p) = (q : ℝ) * Real.pi}
  have hEb : E_b.Countable := by
    apply Set.Countable.biUnion hSbad
    intro p hp
    apply OMA.P_mo_114079.bad_param_countable u3 hu3 OMA.P_mo_114079.v2 p hp.1.2.2.1
    intro t ht
    have h0 := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) ht
    have h1 := congrArg (fun x : OMA.P_mo_114079.P2 => x 1) ht
    simp [u3] at h0 h1
    have ht0 : t = 0 := by linarith [hp.2.2]
    subst ht0
    simp at ht
    exact hp.2.1 ht
  obtain ⟨b, hbIoo, hbNot⟩ :=
    OMA.P_mo_114079.exists_mem_Ioo_not_mem_countable (by norm_num : (3 / 4 : ℝ) < 1) hEb
  rcases hbIoo with ⟨hb_lo, hb_hi⟩
  let v3 : OMA.P_mo_114079.P2 := b • u3
  -- Step 2: avoid S' = {p ∈ S | p ≠ 0 ∧ p ≠ v3 ∧ angle (v2 - p) (v3 - p) ∈ π ℚ} using a ∈ (1/2, 3/4)
  let S' : Set OMA.P_mo_114079.P2 := {p ∈ S | p ≠ 0 ∧ p ≠ v3 ∧
    ∃ q2 : ℚ, InnerProductGeometry.angle (OMA.P_mo_114079.v2 - p) (v3 - p) = (q2 : ℝ) * Real.pi}
  have hS' : S'.Countable := hS.mono (fun _ h => h.1)
  let E_a : Set ℝ := ⋃ p ∈ S', {t : ℝ | ∃ q : ℚ,
    InnerProductGeometry.angle (v3 - p) (t • u4 - p) = (q : ℝ) * Real.pi}
  have hEa : E_a.Countable := by
    apply Set.Countable.biUnion hS'
    intro p hp
    apply OMA.P_mo_114079.bad_param_countable u4 hu4 v3 p hp.2.2.1
    intro t ht
    have h0 := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) ht
    have h1 := congrArg (fun x : OMA.P_mo_114079.P2 => x 1) ht
    simp [u4] at h0 h1
    have hsum : p 0 + p 1 = 0 := by linarith
    have hpBad : p ∈ Sbad := ⟨hp.1, hp.2.1, hsum⟩
    exact hbNot (Set.mem_biUnion hpBad hp.2.2.2)
  obtain ⟨a, haIoo, haNot⟩ :=
    OMA.P_mo_114079.exists_mem_Ioo_not_mem_countable (by norm_num : (1 / 2 : ℝ) < 3 / 4) hEa
  rcases haIoo with ⟨ha_lo, ha_hi⟩
  let v4 : OMA.P_mo_114079.P2 := a • u4
  let v : Fin 5 → OMA.P_mo_114079.P2 := ![OMA.P_mo_114079.v0, OMA.P_mo_114079.v1, OMA.P_mo_114079.v2, v3, v4]
  have hconv : OMA.S_mo_114079.IsConvexPolygon v := by
    intro i j hji hj1
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hji
      | exact absurd rfl hj1
      | (simp [OMA.S_mo_114079.cross2, v, OMA.P_mo_114079.v0, OMA.P_mo_114079.v1,
          OMA.P_mo_114079.v2, v3, v4, u3, u4]; try nlinarith)
  have h0_mem : (0 : OMA.P_mo_114079.P2) ∈ convexHull ℝ (Set.range v) := by
    have hsub : ({OMA.P_mo_114079.v0, OMA.P_mo_114079.v2} : Set OMA.P_mo_114079.P2) ⊆ Set.range v := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    apply convexHull_mono hsub
    rw [convexHull_pair]
    refine ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k; fin_cases k <;> simp [OMA.P_mo_114079.v0, OMA.P_mo_114079.v2] <;> norm_num
  have h0_rat : OMA.S_mo_114079.IsRationalViewingPoint v 0 := by
    refine ⟨h0_mem, ?_, ?_⟩
    · intro i
      fin_cases i <;> intro h
      · have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [v, OMA.P_mo_114079.v0] at this
      · have := congrArg (fun x : OMA.P_mo_114079.P2 => x 1) h; simp [v, OMA.P_mo_114079.v1] at this
      · have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [v, OMA.P_mo_114079.v2] at this
      · have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [v, v3, u3] at this; linarith
      · have := congrArg (fun x : OMA.P_mo_114079.P2 => x 0) h; simp [v, v4, u4] at this; linarith
    · intro i
      have hangle_cos : ∀ (x y : OMA.P_mo_114079.P2) (θ : ℝ),
          0 ≤ θ → θ ≤ Real.pi →
          Real.cos (InnerProductGeometry.angle x y) = Real.cos θ →
          InnerProductGeometry.angle x y = θ := by
        intro x y θ hθ0 hθpi hcos
        exact Real.injOn_cos
          ⟨InnerProductGeometry.angle_nonneg x y, InnerProductGeometry.angle_le_pi x y⟩
          ⟨hθ0, hθpi⟩ hcos
      have hcos2 : Real.cos ((2 : ℝ)⁻¹ * Real.pi) = 0 := by
        rw [show (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have hcos4 : Real.cos ((4 : ℝ)⁻¹ * Real.pi) = Real.sqrt 2 / 2 := by
        rw [show (4 : ℝ)⁻¹ * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
      fin_cases i
      · refine ⟨1 / 2, ?_⟩
        apply hangle_cos _ _ _ (by positivity) (by linarith [Real.pi_pos])
        rw [InnerProductGeometry.cos_angle, PiLp.inner_apply]
        simp [v, OMA.P_mo_114079.v0, OMA.P_mo_114079.v1, Fin.sum_univ_two, hcos2]
      · refine ⟨1 / 2, ?_⟩
        apply hangle_cos _ _ _ (by positivity) (by linarith [Real.pi_pos])
        rw [InnerProductGeometry.cos_angle, PiLp.inner_apply]
        simp [v, OMA.P_mo_114079.v1, OMA.P_mo_114079.v2, Fin.sum_univ_two, hcos2]
      · refine ⟨1 / 4, ?_⟩
        apply hangle_cos _ _ _ (by positivity) (by linarith [Real.pi_pos])
        rw [InnerProductGeometry.cos_angle, PiLp.inner_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [v, OMA.P_mo_114079.v2, v3, u3, Fin.sum_univ_two, hcos4]
        have hbpos : 0 < b := by linarith
        have h2 : Real.sqrt (b ^ 2 + b ^ 2) = b * Real.sqrt 2 := by
          rw [show b ^ 2 + b ^ 2 = b ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hbpos.le]
        rw [h2]
        field_simp [hbpos.ne']
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
      · refine ⟨1 / 2, ?_⟩
        apply hangle_cos _ _ _ (by positivity) (by linarith [Real.pi_pos])
        rw [InnerProductGeometry.cos_angle, PiLp.inner_apply]
        simp [v, v3, v4, u3, u4, Fin.sum_univ_two, hcos2]
        try ring
      · refine ⟨1 / 4, ?_⟩
        apply hangle_cos _ _ _ (by positivity) (by linarith [Real.pi_pos])
        rw [InnerProductGeometry.cos_angle, PiLp.inner_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [v, v4, u4, OMA.P_mo_114079.v0, Fin.sum_univ_two, hcos4]
        have hapos : 0 < a := by linarith
        have h2 : Real.sqrt (a ^ 2 + a ^ 2) = a * Real.sqrt 2 := by
          rw [show a ^ 2 + a ^ 2 = a ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hapos.le]
        rw [h2]
        field_simp [hapos.ne']
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
  have hinf := hall 2 v hconv ⟨0, h0_rat⟩
  have hsub : {p | OMA.S_mo_114079.IsRationalViewingPoint v p} ⊆ {0} := by
    intro p ⟨_, hne_v, hang⟩
    by_contra hp0
    have hpS : p ∈ S := ⟨hne_v 0, hne_v 1, hne_v 2, hang 0, hang 1⟩
    have hpS' : p ∈ S' := ⟨hpS, hp0, hne_v 3, hang 2⟩
    exact haNot (Set.mem_biUnion hpS' (hang 3))
  exact hinf ((Set.finite_singleton 0).subset hsub)
