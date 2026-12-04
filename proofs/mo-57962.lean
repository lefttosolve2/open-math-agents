import OMAStatements.S_mo_57962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  have hk0 : 0 < b * c / (d * a) := by positivity
  have hkpos : 0 < Real.sqrt (b * c / (d * a)) := Real.sqrt_pos.mpr hk0
  have hksq : Real.sqrt (b * c / (d * a)) ^ 2 = b * c / (d * a) := Real.sq_sqrt hk0.le
  generalize Real.sqrt (b * c / (d * a)) = k at hkpos hksq ⊢
  have hda : 0 < d * a := by positivity
  have hk' : k ^ 2 * (d * a) = b * c := by
    rw [hksq]
    exact div_mul_cancel₀ _ hda.ne'
  constructor
  · -- existence: l = 1, α = p / a, β = p k / b, m = p k a / (p c) with p = 1 / (2 (1 + k))
    obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 1 / (2 * (1 + k)) := ⟨_, rfl⟩
    have hp : 0 < p := by
      rw [hpdef]
      positivity
    have hpk : p + p * k = 1 / 2 := by
      have h2 : (2 * (1 + k)) ≠ 0 := by positivity
      have h3 : p * (2 * (1 + k)) = 1 := by
        rw [hpdef]
        exact div_mul_cancel₀ _ h2
      linarith
    have h1 : (1 : ℝ) * (p / a) * a = p := by
      rw [one_mul]
      exact div_mul_cancel₀ _ ha.ne'
    have h2 : (1 : ℝ) * (p * k / b) * b = p * k := by
      rw [one_mul]
      exact div_mul_cancel₀ _ hb.ne'
    have h3 : p * k * a / (p * c) * (p / a) * c = p * k := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring
    have h4 : p * k * a / (p * c) * (p * k / b) * d = p := by
      rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination p ^ 2 * hk'
    refine ⟨1, p * k * a / (p * c), p / a, p * k / b, one_pos, by positivity, by positivity,
      by positivity, ?_⟩
    unfold OMA.S_mo_57962.Balanced
    rw [h1, h2, h3, h4]
    refine ⟨hpk, ?_, hpk, ?_⟩ <;> linarith
  · -- uniqueness
    intro l m α β hl hm hα hβ hB
    obtain ⟨e1, e2, e3, e4⟩ := hB
    have hqr : l * β * b = m * α * c := by linarith
    have hps : l * α * a = m * β * d := by linarith
    have hp : 0 < l * α * a := by positivity
    have hq : 0 < l * β * b := by positivity
    have key : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (a * d) := by
      ring
    rw [← hps, ← hqr] at key
    have hsq : (l * α * a * k) ^ 2 = (l * β * b) ^ 2 := by
      have h : (l * α * a * k) ^ 2 * (d * a) = (l * β * b) ^ 2 * (d * a) := by
        linear_combination (l * α * a) ^ 2 * hk' + key
      exact mul_right_cancel₀ hda.ne' h
    have hqk : l * α * a * k = l * β * b :=
      (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    refine ⟨?_, hqr, hps⟩
    rw [eq_div_iff (by positivity)]
    linarith
