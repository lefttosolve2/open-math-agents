import OMAStatements.S_mo_467688
import Mathlib

namespace Mo467688

open Set OMA.S_mo_467688

theorem B_ge (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) : 1 ≤ 1 + c * x := by
  have h := mul_nonneg hc hx
  linarith

theorem hasDeriv_lin (c x : ℝ) : HasDerivAt (fun y : ℝ => 1 + c * y) c x := by
  have h := ((hasDerivAt_id' x).const_mul c).const_add 1
  simpa using h

theorem hasDeriv_gain (c k x : ℝ) (hB : 0 < 1 + c * x) :
    HasDerivAt (gain c k) (k * c * (1 + c * x) ^ (-k - 1)) x := by
  have h2 := (hasDeriv_lin c x).rpow_const (p := -k) (Or.inl hB.ne')
  have h3 := h2.const_sub 1
  have e : k * c * (1 + c * x) ^ (-k - 1) = -(c * -k * (1 + c * x) ^ (-k - 1)) := by ring
  rw [e]
  exact h3

theorem gain_nonneg (c k x : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) : 0 ≤ gain c k x := by
  unfold gain
  have h := Real.rpow_le_one_of_one_le_of_nonpos (B_ge c x hc hx) (by linarith : -k ≤ 0)
  linarith

theorem gain_mono (c k x y : ℝ) (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gain c k x ≤ gain c k y := by
  unfold gain
  have h0 : 0 < 1 + c * x := by linarith [B_ge c x hc hx]
  have h1 : 1 + c * x ≤ 1 + c * y := by linarith [mul_le_mul_of_nonneg_left hxy hc]
  have h2 := Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith : -k ≤ 0)
  linarith

theorem D_ge (d g c k x : ℝ) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) :
    d ≤ d + g * gain c k x := by
  have h := mul_nonneg hg (gain_nonneg c k x hc hk hx)
  linarith

theorem hasDeriv_score (a d g c k x : ℝ) (hB : 0 < 1 + c * x)
    (hD : d + g * gain c k x ≠ 0) :
    HasDerivAt (score a d g c k)
      (-(residual a d g c k x) / (d + g * gain c k x) ^ 2) x := by
  have hG := hasDeriv_gain c k x hB
  have hnum : HasDerivAt (fun y => a * gain c k y)
      (a * (k * c * (1 + c * x) ^ (-k - 1))) x := hG.const_mul a
  have hden : HasDerivAt (fun y => d + g * gain c k y)
      (g * (k * c * (1 + c * x) ^ (-k - 1))) x := (hG.const_mul g).const_add d
  have hq := hnum.div hden hD
  have hs := hq.sub (hasDerivAt_id' x)
  have e : -(residual a d g c k x) / (d + g * gain c k x) ^ 2
      = (a * (k * c * (1 + c * x) ^ (-k - 1)) * (d + g * gain c k x)
          - a * gain c k x * (g * (k * c * (1 + c * x) ^ (-k - 1))))
          / (d + g * gain c k x) ^ 2 - 1 := by
    unfold OMA.S_mo_467688.residual
    field_simp
    ring
  rw [e]
  exact hs

theorem residual_mono (a d g c k x y : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) (hxy : x ≤ y) :
    residual a d g c k x ≤ residual a d g c k y := by
  unfold OMA.S_mo_467688.residual
  have hG := gain_mono c k x y hc hk hx hxy
  have hDx := D_ge d g c k x hg hc hk hx
  have hDxy : d + g * gain c k x ≤ d + g * gain c k y := by
    linarith [mul_le_mul_of_nonneg_left hG hg]
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hDxy 2
  have h0 : 0 < 1 + c * x := by linarith [B_ge c x hc hx]
  have h1 : 1 + c * x ≤ 1 + c * y := by linarith [mul_le_mul_of_nonneg_left hxy hc]
  have h2 := Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith : -k - 1 ≤ 0)
  have hK : 0 ≤ a * d * c * k := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hK
  linarith

theorem residual_strict (a d g c k x y : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g)
    (hc : 0 < c) (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y) :
    residual a d g c k x < residual a d g c k y := by
  unfold OMA.S_mo_467688.residual
  have hG := gain_mono c k x y hc.le hk hx hxy.le
  have hDx := D_ge d g c k x hg hc.le hk hx
  have hDxy : d + g * gain c k x ≤ d + g * gain c k y := by
    linarith [mul_le_mul_of_nonneg_left hG hg]
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hDxy 2
  have h0 : 0 < 1 + c * x := by linarith [B_ge c x hc.le hx]
  have h1 : 1 + c * x < 1 + c * y := by linarith [mul_lt_mul_of_pos_left hxy hc]
  have h2 := Real.rpow_lt_rpow_of_neg h0 h1 (by linarith : -k - 1 < 0)
  have hK : 0 < a * d * c * k := by positivity
  have h3 := mul_lt_mul_of_pos_left h2 hK
  linarith

theorem res0 (a d g c k : ℝ) : residual a d g c k 0 = d ^ 2 - a * d * c * k := by
  unfold OMA.S_mo_467688.residual gain
  simp [Real.one_rpow]

theorem part1 (a d g c k : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) (x : ℝ) (hx : 0 < x) :
    (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔ residual a d g c k x = 0 := by
  have hDpos : ∀ z : ℝ, 0 ≤ z → 0 < d + g * gain c k z := by
    intro z hz
    linarith [D_ge d g c k z hg hc hk hz]
  have hderiv : ∀ z : ℝ, 0 ≤ z → HasDerivAt (score a d g c k)
      (-(residual a d g c k z) / (d + g * gain c k z) ^ 2) z := by
    intro z hz
    exact hasDeriv_score a d g c k z (by linarith [B_ge c z hc hz]) (hDpos z hz).ne'
  constructor
  · intro hmax
    have hloc : IsLocalMax (score a d g c k) x := by
      apply Filter.eventually_of_mem (Ioi_mem_nhds hx)
      intro y hy
      exact hmax y hy
    have h0 := hloc.hasDerivAt_eq_zero (hderiv x hx.le)
    have h1 : (d + g * gain c k x) ^ 2 ≠ 0 := (pow_pos (hDpos x hx.le) 2).ne'
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · linarith
    · exact absurd h0 h1
  · intro hres y hy
    rcases le_total x y with hxy | hyx
    · have hanti : AntitoneOn (score a d g c k) (Ici x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici x)
        · intro z hz
          exact (hderiv z (le_trans hx.le hz)).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Ici] at hz
          exact (hderiv z (le_trans hx.le (le_of_lt hz))).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Ici] at hz
          have hz0 : 0 ≤ z := le_trans hx.le (le_of_lt hz)
          rw [(hderiv z hz0).deriv]
          have h1 := residual_mono a d g c k x z ha hd hg hc hk hx.le (le_of_lt hz)
          rw [hres] at h1
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_pos (hDpos z hz0) 2).le
      exact hanti (Set.mem_Ici.mpr le_rfl) hxy hxy
    · have hmono : MonotoneOn (score a d g c k) (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · intro z hz
          exact (hderiv z hz.1).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          exact (hderiv z hz.1.le).differentiableAt.differentiableWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hderiv z hz.1.le).deriv]
          have h1 := residual_mono a d g c k z x ha hd hg hc hk hz.1.le hz.2.le
          rw [hres] at h1
          exact div_nonneg (by linarith) (pow_pos (hDpos z hz.1.le) 2).le
      exact hmono ⟨hy.le, hyx⟩ ⟨hx.le, le_rfl⟩ hyx

theorem part2 (a d g c k : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) :
    (∃! x : ℝ, 0 < x ∧ residual a d g c k x = 0) ↔ d < a * c * k := by
  constructor
  · rintro ⟨x, ⟨hx, hres⟩, _⟩
    by_contra hcon
    rw [not_lt] at hcon
    have h0 : 0 ≤ residual a d g c k 0 := by
      rw [res0]
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hcon)]
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · subst hc0
      have e : residual a d g 0 k x = d ^ 2 := by
        unfold OMA.S_mo_467688.residual gain
        simp [Real.one_rpow]
      rw [e] at hres
      have h1 := pow_pos hd 2
      linarith
    · have h1 := residual_strict a d g c k 0 x ha hd hg hcpos hk le_rfl hx
      linarith
  · intro hlt
    have hcpos : 0 < c := by
      by_contra h
      have hc0 : c = 0 := le_antisymm (not_lt.mp h) hc
      rw [hc0] at hlt
      simp at hlt
      linarith
    have h0 : residual a d g c k 0 < 0 := by
      rw [res0]
      nlinarith [mul_pos hd (sub_pos.mpr hlt)]
    obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = a * k / d := ⟨_, rfl⟩
    have hXpos : 0 < X := by
      rw [hXdef]
      positivity
    have hX : 0 < residual a d g c k X := by
      unfold OMA.S_mo_467688.residual
      have hD := D_ge d g c k X hg hc hk hXpos.le
      have hsq : d ^ 2 ≤ (d + g * gain c k X) ^ 2 := pow_le_pow_left₀ hd.le hD 2
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 + c * X := ⟨_, rfl⟩
      have hβ1 : 1 ≤ β := by
        rw [hβ]
        exact B_ge c X hc hXpos.le
      have hβpos : 0 < β := by linarith
      have hβd : d * β = d + a * c * k := by
        rw [hβ, hXdef]
        field_simp
      have hpow : β ^ (-k - 1) ≤ β⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      have hK : 0 ≤ a * d * c * k := by positivity
      have h1 : a * d * c * k * β ^ (-k - 1) ≤ a * d * c * k * β⁻¹ :=
        mul_le_mul_of_nonneg_left hpow hK
      have h2 : a * d * c * k * β⁻¹ < d ^ 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hβpos]
        have e : d ^ 2 * β = d ^ 2 + a * d * c * k := by
          rw [show d ^ 2 * β = d * (d * β) by ring, hβd]
          ring
        rw [e]
        linarith [pow_pos hd 2]
      rw [← hβ]
      linarith
    have hcont : ContinuousOn (residual a d g c k) (Icc 0 X) := by
      intro z hz
      apply ContinuousAt.continuousWithinAt
      have hB : 0 < 1 + c * z := by linarith [B_ge c z hc hz.1]
      have hgc := (hasDeriv_gain c k z hB).continuousAt
      have hpc := ((hasDeriv_lin c z).rpow_const (p := -k - 1) (Or.inl hB.ne')).continuousAt
      exact ((continuousAt_const.add (continuousAt_const.mul hgc)).pow 2).sub
        (continuousAt_const.mul hpc)
    have hivt := intermediate_value_Icc hXpos.le hcont
    obtain ⟨x, hxI, hx0⟩ := hivt ⟨h0.le, hX.le⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxI.1 with h | h
      · rw [← h] at hx0
        linarith
      · exact h
    refine ⟨x, ⟨hxpos, hx0⟩, ?_⟩
    rintro y ⟨hy, hy0⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := residual_strict a d g c k y x ha hd hg hcpos hk hy.le h
      linarith
    · have h1 := residual_strict a d g c k x y ha hd hg hcpos hk hxpos.le h
      linarith

theorem part3 (a d g c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 0 < x) :
    ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20 := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 + c * x := ⟨_, rfl⟩
  have hβ1 : 1 < β := by
    rw [hβ]
    linarith [mul_pos hc hx]
  have hβpos : 0 < β := by linarith
  have hpow : ∀ n : ℕ, (β ^ (-(1 / 4 : ℝ))) ^ n = β ^ (-(1 / 4 : ℝ) * n) := by
    intro n
    rw [Real.rpow_mul hβpos.le, Real.rpow_natCast]
  refine ⟨β ^ (-(1 / 4 : ℝ)), ⟨Real.rpow_pos_of_pos hβpos _,
    Real.rpow_lt_one_of_one_lt_of_neg hβ1 (by norm_num)⟩, ?_, ?_, ?_⟩
  · rw [← hβ, hpow]
    have e : (-(1 / 4 : ℝ) * (4 : ℕ)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ hβpos.ne']
  · unfold OMA.S_mo_467688.residual gain
    rw [← hβ, hpow]
    have e : (-(1 / 4 : ℝ) * (5 : ℕ)) = -(1 / 4) - 1 := by norm_num
    rw [e]
    ring
  · unfold OMA.S_mo_467688.residual gain
    rw [← hβ, hpow, hpow]
    have e1 : (-(1 / 4 : ℝ) * (16 : ℕ)) = -4 := by norm_num
    have e2 : (-(1 / 4 : ℝ) * (20 : ℕ)) = -4 - 1 := by norm_num
    rw [e1, e2]

theorem main' (a d g c k : ℝ) (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) :
    ((∀ x > 0, (∀ y > 0, score a d g c k y ≤ score a d g c k x) ↔
        residual a d g c k x = 0) ∧
    ((∃! x : ℝ, 0 < x ∧ residual a d g c k x = 0) ↔ d < a * c * k) ∧
    (0 < c → ∀ x > 0, ∃ t ∈ Ioo (0 : ℝ) 1, t ^ 4 * (1 + c * x) = 1 ∧
      residual a d g c (1 / 4) x = (d + g * (1 - t)) ^ 2 - a * d * c / 4 * t ^ 5 ∧
      residual a d g c 4 x = (d + g * (1 - t ^ 16)) ^ 2 - a * d * c * 4 * t ^ 20)) :=
  ⟨fun x hx => part1 a d g c k ha hd hg hc hk x hx, part2 a d g c k ha hd hg hc hk,
    fun hcpos x hx => part3 a d g c hcpos x hx⟩

end Mo467688

theorem OMA.solution : type_of% @OMA.S_mo_467688.main := fun a d g c k ha hd hg hc hk => Mo467688.main' a d g c k ha hd hg hc hk
